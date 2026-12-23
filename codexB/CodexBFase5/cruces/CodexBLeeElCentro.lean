import CodexBBitsDeLaRed
import CodexBAnchoDeInversion

/- Codex B · Cada centro tiene un radio finito en que es el único
   viajero con ese mapa ordenado. Basta una inversión y un tramo
   adicional fijado de antemano en función de su radio. -/
namespace CodexBLeeElCentro
open CodexBOrdenDelMapa (limite)
open CodexBBitsDeLaRed (bits)
open CodexBRedEnUno (Igual Reconoce)
open CodexBEncuentroDieciseis (viajero)
open CodexBComparacionDeRutas (Inversion acota pasa)
open CodexBInversionEnCadaClase (todas)
open IgualdadIdentitaria
open scoped Classical
variable {x X R S : ℕ}
set_option maxHeartbeats 2800000

theorem binaria (r : 188*R≤45+S-1) : limite (R*45)≤2^(45+S) := by
  have b : (2:ℕ)^(R*45)≤3^(R*45) := Nat.pow_le_pow_left (by decide) _
  calc
    limite (R*45) ≤ 2*(6^(R*45)*3^(R*45)) := by
      unfold limite
      rw [Nat.mul_add]
      have := Nat.mul_le_mul_left (6^(R*45)) b
      omega
    _ = 2*((18:ℕ)^45)^R := by rw [←mul_pow,Nat.mul_comm R 45,pow_mul,show 6*3=18 by decide]
    _ ≤ 2*((2:ℕ)^188)^R :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide +kernel) _)
    _ = 2^(188*R+1) := by rw [←pow_mul,pow_succ']
    _ ≤ 2^(45+S) := Nat.pow_le_pow_right (by decide) (by omega)

theorem suficiente (h : viajero x) (p : Inversion R x)
    (r : R≤S) (k : 188*R≤44+S) : Reconoce S x := by
  intro X _ c
  have g := bits h c
  obtain ⟨F,f⟩ := c
  have z := acota (pasa f r p)
  have a := binaria (R:=R) (S:=S) (by omega)
  unfold Nat.ModEq at g
  rw [Nat.mod_eq_of_lt ((acota p).trans_le a),Nat.mod_eq_of_lt (z.trans_le a)] at g
  exact g.symm

theorem finito (h : viajero x) : ∃ S, Reconoce S x := by
  obtain ⟨R,p⟩ := todas h
  exact ⟨188*R,suficiente h p (by omega) (by omega)⟩

noncomputable def minimo (x : ℕ) := if h : viajero x then Nat.find (finito h) else 0

theorem realiza (h : viajero x) : Reconoce (minimo x) x := by
  rw [minimo,dite_eq_left h]
  exact Nat.find_spec (finito h)

theorem menor (h : viajero x) (p : Reconoce R x) : minimo x≤R := by
  rw [minimo,dite_eq_left h]
  exact Nat.find_min' (finito h) p

theorem alto (h : viajero x) (p : ¬Identicos x 1) : 11<minimo x := by
  by_contra! l
  obtain ⟨y,t,e,v⟩ := CodexBRedEnUno.laboratorio h l
  exact p ((realiza h y t e) ▸ v)

theorem grande (f : CodexBCartaEnUno.Tramo (2^71)) (h : viajero x)
    (p : ¬Identicos x 1) : 1268981416<minimo x :=
  CodexBRedEnUno.limite f h p (realiza h)

end CodexBLeeElCentro
#print axioms CodexBLeeElCentro.binaria
#print axioms CodexBLeeElCentro.suficiente
#print axioms CodexBLeeElCentro.finito
#print axioms CodexBLeeElCentro.realiza
#print axioms CodexBLeeElCentro.alto
#print axioms CodexBLeeElCentro.grande
