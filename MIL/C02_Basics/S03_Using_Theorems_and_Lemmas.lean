module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MIL.Common

variable (a b c d e : ℝ)
open Real         -- 使用mathlib已经写好的命名空间Real

#check (le_refl : ∀ a : ℝ, a ≤ a) --小于等于的自反性
#check (le_trans : a ≤ b → b ≤ c → a ≤ c)

/-  关于 → 运算的法则.
### 核心：Lean 的 `→` 是【右结合】的函数类型

```
h1 : a ≤ b
h2 : b ≤ c
le_trans : (a ≤ b) → ((b ≤ c) → (a ≤ c))
```
-/







section
variable (h : a ≤ b) (h' : b ≤ c)  --命题也是一种变量.

#check (le_refl : ∀ a : Real, a ≤ a)


/-
`le_refl` 里面的 `∀ a : Real, a ≤ a`

- 这个 `a` 是**全称量词绑定的局部变量**，只在 `∀` 后面这个公式内部生效；
- 相当于：`∀ (x : Real), x ≤ x`，你换成别的名字完全一样。

-/






#check (le_refl a : a ≤ a)
#check (le_trans : a ≤ b → b ≤ c → a ≤ c)
#check (le_trans h : b ≤ c → a ≤ c)


/-
(le_trans h : b ≤ c → a ≤ c)
表示应用定理le_trans  这个定理是两个命题输入   a ≤ b ,   b ≤ c ,  一个命题输出 a ≤ c
所以(le_trans h : b ≤ c → a ≤ c) 这一行表示, h 是一个命题表示(h : a ≤ b), 用他填补le_trans 这个命题的第一个参数. 那么定理输入2个命题, 返回一个命题就变成了 输入一个命题, 输出一个命题.


-/
#check (le_trans h h' : a ≤ c)
/-
跟上面一样, 这次是输入2个命题,来填补命题的输入.所以 h h'直接输出结果 a ≤ c
-/

end
















/-
apply:  要证明..只需证明
所以等于反向证明.


`apply le_trans` 之后，**分裂出多个子目标**；每一个 `·` 代表【单独拿下一个子目标，这一行的 tactic 只用来解决它】
-/




/-
这些事一个问题, 可以有不同写法-/
example (x y z : ℝ) (h₀ : x ≤ y) (h₁ : y ≤ z) : x ≤ z := by
  apply le_trans
  · apply h₀
  · apply h₁

example (x y z : ℝ) (h₀ : x ≤ y) (h₁ : y ≤ z) : x ≤ z := by
  apply le_trans h₀
  apply h₁

example (x y z : ℝ) (h₀ : x ≤ y) (h₁ : y ≤ z) : x ≤ z :=
  le_trans h₀ h₁


















/-
这俩也是一题多解-/
example (x : ℝ) : x ≤ x := by
  apply le_refl

example (x : ℝ) : x ≤ x :=
  le_refl x











#check (le_refl : ∀ a, a ≤ a)
#check (le_trans : a ≤ b → b ≤ c → a ≤ c)
#check (lt_of_le_of_lt : a ≤ b → b < c → a < c)
#check (lt_of_lt_of_le : a < b → b ≤ c → a < c)
#check (lt_trans : a < b → b < c → a < c)









-- Try this.
example (h₀ : a ≤ b) (h₁ : b < c) (h₂ : c ≤ d) (h₃ : d < e) : a < e := by
  apply lt_of_le_of_lt h₀  --到这步时候右边infoView会写出来b<e. 也就是apply应用之后. 需要的目标发生了改变.
  apply lt_trans h₁
  apply lt_of_le_of_lt h₂
  apply h₃

example (h₀ : a ≤ b) (h₁ : b < c) (h₂ : c ≤ d) (h₃ : d < e) : a < e := by
  linarith

section

example (h : 2 * a ≤ 3 * b) (h' : 1 ≤ a) (h'' : d = 2) : d + a ≤ 5 * b := by
  linarith

end










example (h : 1 ≤ a) (h' : b ≤ c) : 2 + a + exp b ≤ 3 * a + exp c := by
  linarith [exp_le_exp.mpr h']   -- mpr是从右推向左.  module ponent return. 就是从右向左.  所以用的就是 b≤ c →  exp b≤ exp c


#check (exp_le_exp : exp a ≤ exp b ↔ a ≤ b)
#check (exp_lt_exp : exp a < exp b ↔ a < b)
#check (log_le_log : 0 < a → a ≤ b → log a ≤ log b)
#check (log_lt_log : 0 < a → a < b → log a < log b)
#check (add_le_add : a ≤ b → c ≤ d → a + c ≤ b + d)
#check (add_le_add_right : a ≤ b → ∀ c, c + a ≤ c + b)
#check (add_le_add_left : a ≤ b → ∀ c, a + c ≤ b + c)
#check (add_lt_add_of_le_of_lt : a ≤ b → c < d → a + c < b + d)
#check (add_lt_add_of_lt_of_le : a < b → c ≤ d → a + c < b + d)
#check (add_lt_add_right : a < b → ∀ c, c + a < c + b)
#check (add_lt_add_left : a < b → ∀ c, a + c < b + c)
#check (add_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a + b)
#check (add_pos : 0 < a → 0 < b → 0 < a + b)
#check (add_pos_of_pos_of_nonneg : 0 < a → 0 ≤ b → 0 < a + b)
#check (exp_pos : ∀ a, 0 < exp a)

example (h : a ≤ b) : exp a ≤ exp b := by
  rw [exp_le_exp]
  exact h   -- 写成apply h也可以.

example (h₀ : a ≤ b) (h₁ : c < d) : a + exp c + e < b + exp d + e := by
  apply add_lt_add_of_lt_of_le
  · apply add_lt_add_of_le_of_lt h₀
    apply exp_lt_exp.mpr h₁
  apply le_refl

example (h₀ : d ≤ e) : c + exp (a + d) ≤ c + exp (a + e) := by
  apply add_le_add_right  -- apply 等于反着证明. 每一次都找什么定理的结论是要证明的.然后apply之后返回前提结论.
  apply exp_le_exp.mpr
  apply add_le_add_right
  apply h₀

example : (0 : ℝ) < 1 := by norm_num

example (h : a ≤ b) : log (1 + exp a) ≤ log (1 + exp b) := by
  have h₀ : 0 < 1 + exp a := by
    linarith [exp_pos a]
  apply log_le_log h₀
  apply add_le_add_right
  apply exp_le_exp.mpr
  apply h

















example : 0 ≤ a ^ 2 := by
  -- apply?
  exact sq_nonneg a

example (h : a ≤ b) : c - exp b ≤ c - exp a := by
    apply add_le_add_right
    apply neg_le_neg      -- 等式两边乘以负一.
    apply exp_le_exp.mpr
    apply h













example : 2*a*b ≤ a^2 + b^2 := by
  have h : 0 ≤ a^2 - 2*a*b + b^2
  calc
    a^2 - 2*a*b + b^2 = (a - b)^2 := by ring
    _ ≥ 0 := by apply pow_two_nonneg

  calc
    2*a*b = 2*a*b + 0 := by ring
    _ ≤ 2*a*b + (a^2 - 2*a*b + b^2) := add_le_add (le_refl _) h
    _ = a^2 + b^2 := by ring   -- 四则运算用by ring就行.










example : 2*a*b ≤ a^2 + b^2 := by
  have h : 0 ≤ a^2 - 2*a*b + b^2
  calc
    a^2 - 2*a*b + b^2 = (a - b)^2 := by ring
    _ ≥ 0 := by apply pow_two_nonneg
  linarith










example : |a*b| ≤ (a^2 + b^2)/2 := by
sorry  --这个太难了!!!!!!!!

/-
--   对 `P ∧ Q` 用 constructor（你刚才的例子）
目标：`A ∧ B`
```
constructor
· 证 A
· 证 B
```




-/
#check abs_le'.mpr
