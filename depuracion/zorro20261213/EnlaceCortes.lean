/- Un certificado por rama. Cada término da dos multiplicidades del
   prefijo hasta un mismo estado y la cantidad común de continuaciones.
   Una vez pagado el prefijo se usa la inducción sobre la longitud. -/
import AnchoRetorno
namespace Franjas.Enlace
open Estrecha
set_option maxHeartbeats 6000000

structure CuentaEstado where
  unida : Nat
  sola : Nat
  final : Nat

def conCorte (xs : List CuentaEstado) :=
  (xs.map fun x => x.unida*x.final).sum

def sinCorte (xs : List CuentaEstado) :=
  (xs.map fun x => x.sola*x.final).sum

def Domina (r c a b : Nat) (xs : List CuentaEstado) :=
  ∀ x ∈ xs, b*x.unida ≤ a*2^(r*c/100000)*x.sola

theorem dot {r c a b : Nat} {xs : List CuentaEstado} (h : Domina r c a b xs) :
    b*conCorte xs ≤ a*2^(r*c/100000)*sinCorte xs := by
  induction xs with
  | nil => simp [conCorte,sinCorte]
  | cons x xs ih =>
    have v := Nat.mul_le_mul_right x.final (h x (by simp))
    have u := ih fun y hy => h y (by simp [hy])
    simp only [conCorte,sinCorte,List.map_cons,List.sum_cons] at u ⊢
    rw [Nat.mul_add,Nat.mul_add (a*_)]
    rw [Nat.mul_assoc b, Nat.mul_assoc (a*_)] at v
    exact Nat.add_le_add v u

def Rama (r c a b N C : Nat) :=
  ∃ xs, Domina r c a b xs ∧ conCorte xs=C ∧ sinCorte xs=N

theorem pasoRama {r d l c a b N C : Nat}
    (t : c≤l) (h : Rama r c a b N C) (m : N≤techo r d (l-c)) :
    b*C ≤ a*techo r d l := by
  obtain ⟨xs,q,e,f⟩ := h
  have p := dot q
  rw [e,f,Nat.mul_assoc a] at p
  apply Nat.le_trans p
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_left _ m)
  unfold techo
  rw [← Nat.pow_add]
  have u : r*c+r*(l-c)=r*l := by rw [←Nat.mul_add,Nat.add_sub_of_le t]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Certificado (r d h a b : Nat) (Q : Nat → Nat) :=
  (∀ l<126797+h, Q l≤techo r d l) ∧
  (∀ l, 126797+h≤l → ∃ x y, Q l≤x+y ∧
    Rama r 125743 a (a+b) (Q (l-125743)) x ∧
    Rama r 126797 b (a+b) (Q (l-126797)) y)

theorem extender {r d h a b : Nat} {Q : Nat → Nat}
    (p : 0<a+b) (k : Certificado r d h a b Q) :
    ∀ l, Q l ≤ techo r d l := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases v : l<126797+h
    · exact k.1 l v
    obtain ⟨x,y,m,u,w⟩ := k.2 l (by omega)
    have e := pasoRama (by omega : 125743≤l) u (ih (l-125743) (by omega))
    have f := pasoRama (by omega : 126797≤l) w (ih (l-126797) (by omega))
    apply Nat.le_of_mul_le_mul_left _ p
    apply Nat.le_trans (Nat.mul_le_mul_left _ m)
    rw [Nat.mul_add, Nat.add_mul a b (techo r d l)]
    exact Nat.add_le_add e f

theorem capacidad {r d h a b : Nat} {Q : Nat → Nat}
    (p : 0<a+b) (k : Certificado r d h a b Q)
    (u : 10000≤r) (v : 16≤d) (l : Nat) :
    limite (Q l) l ≤ 2^(r*l/100000+d+15) := by
  have f := extender p k l
  have g := Nat.mul_le_mul_right l u
  let s := r*l/100000
  have x : s<2^s := Nat.lt_two_pow_self
  have y : 2^(s+5)≤techo r d l :=
    Nat.pow_le_pow_right (by decide) (by unfold s; omega)
  rw [Nat.pow_add,show 2^5=32 by decide] at y
  have w : l+22 ≤ techo r d l := by unfold s at x y; omega
  rw [Nat.pow_add _ _ 15,show 2^15=32768 by decide]
  change 25781*Q l+l+22≤techo r d l*32768
  omega

#print axioms dot
#print axioms pasoRama
#print axioms extender
#print axioms capacidad
end Franjas.Enlace
