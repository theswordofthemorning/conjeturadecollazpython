import CodexBAlcanzaCadaViajero
import CodexBCicloTernario

/- Codex B · Colocación a plazo fijo y con exactamente un paso impar.
   El lugar del impar absorbe toda la dependencia ternaria. -/
namespace CodexBUnImparEnFechaFija
open Salidas (iterar sumar T)
open Reinicios (peso)
open CodexBVentanaTernaria (largo potencia)
open CodexBCopiasEnProgresion (quita)
attribute [local irreducible] T iterar peso
variable {y z v b c L Q A n m : ℕ}
set_option maxHeartbeats 1100000

def Ajuste (Q A L z n : ℕ) : Prop :=
  ∃ b<largo Q, 3*(A+3^Q*n)+2^b=2^L*z

theorem ceros (v b : ℕ) : peso b (2^b*v)=0 := by
  induction b with
  | zero => rw [peso]
  | succ b ih =>
    rw [peso,pow_succ',mul_assoc,show T (2*(2^b*v))=2^b*v by
      rw [T,ite_eq_left (by omega)];omega,show (2*(2^b*v))%2=0 by omega,ih]

theorem recorre (e : 3*y+2^b=2^L*z) (l : b<L) :
    iterar L y=z ∧ peso L y=1 := by
  obtain ⟨c,r⟩ := Nat.exists_eq_add_of_le l
  rw [show L=b+(c+1) by omega] at e ⊢
  rw [pow_add,mul_assoc (2^b)] at e
  have d : 2^b ∣ y := by
    apply (show Nat.Coprime (2^b) 3 from (by decide : Nat.Coprime 2 3).pow_left _).dvd_of_dvd_mul_left
    exact (Nat.dvd_add_left (dvd_refl (2^b))).mp (e.symm ▸ dvd_mul_right _ _)
  obtain ⟨v,rfl⟩ := d
  have f : 3*v+1=2^(c+1)*z := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^b)
    rw [←e];ring
  rw [pow_succ',mul_assoc] at f
  have a : v%2=1 := by omega
  have t : T v=2^c*z := by rw [T,ite_eq_right (by omega)];omega
  rw [sumar,Cota.sumaPeso,ceros,quita,iterar,peso,t,quita,ceros,a]
  exact ⟨rfl,rfl⟩

theorem existe (u : z%3≠0) (t : 3*A+2^(largo Q-1)≤2^L*z) :
    ∃ n, Ajuste Q A L z n := by
  have t0 : 3*A≤2^L*z := (Nat.le_add_right _ _).trans t
  have s := CodexBPasoTernario.unidad z u L
  have r : (2^L*z-3*A)%3≠0 := by
    intro k
    apply s
    rw [show 2^L*z=2^L*z-3*A+3*A by exact (Nat.sub_add_cancel t0).symm,Nat.add_mul_mod_self_left,k]
  obtain ⟨b,g,e⟩ := potencia r Q
  have c : 2^b≤2^(largo Q-1) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨n,a⟩ := (Nat.modEq_iff_dvd' (show 2^b≤2^L*z-3*A by omega)).mp e
  rw [pow_succ',mul_assoc] at a
  refine ⟨n,b,g,?_⟩
  rw [mul_add]
  omega

theorem unica (e : Ajuste Q A L z n) (f : Ajuste Q A L z m) : n=m := by
  obtain ⟨b,h,p⟩ := e
  obtain ⟨c,g,r⟩ := f
  have u : 3*A+2^b ≡ 3*A+2^c [MOD 3^(Q+1)] := by
    have q (d a : ℕ) : 3*(A+3^Q*a)+2^d ≡ 3*A+2^d [MOD 3^(Q+1)] := by
      rw [show 3*(A+3^Q*a)+2^d=3*A+2^d+3^(Q+1)*a by rw [pow_succ];ring]
      exact Nat.add_mul_mod_self_left _ _ _
    exact (q b n).symm.trans ((p.trans r.symm) ▸ q c m)
  have w := CodexBCicloTernario.distingue u h
  rw [Nat.mod_eq_of_lt g] at w
  rw [w] at p
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^Q) (by omega)

theorem inclina (e : Ajuste Q A L z n) (u : ℕ) :
    Ajuste Q A L (z+3^(Q+1)*u) (n+2^L*u) := by
  obtain ⟨b,h,p⟩ := e
  refine ⟨b,h,?_⟩
  calc
    _=3*(A+3^Q*n)+2^b+2^L*(3^(Q+1)*u) := by rw [pow_succ];ring
    _=_ := by rw [p,mul_add]

end CodexBUnImparEnFechaFija
#print axioms CodexBUnImparEnFechaFija.ceros
#print axioms CodexBUnImparEnFechaFija.recorre
#print axioms CodexBUnImparEnFechaFija.existe
#print axioms CodexBUnImparEnFechaFija.unica
#print axioms CodexBUnImparEnFechaFija.inclina
