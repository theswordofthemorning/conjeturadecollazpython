import CodexBLaParidadQueFaltaba

/- Codex B · R331. El tiempo mínimo de k enlaces identifica un ascenso impar. Su primer sitio posible depende de la paridad de k. -/
namespace CodexBElPrimerSitioDeTiempoMinimo
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBOchoFilas (origen concreta impares)
open CodexBPalabrasDeCincoLetras (pasos avanza)
open CodexBUltimoTipoSuficiente (Filas exacta relojes)
open Salidas (iterar sumar T)
open Reinicios (peso)
open CodexBLaParidadQueFaltaba (bit tipo8 clasico congruencia recupera)
open CodexBCincoLetras (de_sitio)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y n i j k r L P : ℕ} {d : ℤ}
set_option maxHeartbeats 1750000

theorem rapida (p : Sitio x) :
    (largo x=1 ↔ x%2=1) ∧ (x%2=1 → 2*(U x+1)=3*(x+1)) := by
  obtain ⟨f,k,rfl⟩ := (show ∃ f k, x = inicio f k from ⟨_,_,origen p⟩)
  rw [largo,(concreta f k).1,(CodexBOchoFilas.avanza f k).1]
  cases f <;> simp [tabla,inicio,fin] <;> omega

theorem minimo (p : Sitio x) (k : ℕ) : tiempo x k=k ↔ 2^k∣x+1 := by
  induction k generalizing x with
  | zero => simp [tiempo]
  | succ k ih =>
    rw [tiempo,pow_succ']
    have a := (cotas (U x) k).1
    have b := (CodexBRetornoDeLetras.plazo x).1
    have g := (by decide : Nat.Coprime 2 3).pow_left (k+1)
    rw [pow_succ'] at g
    constructor
    · intro u
      have s := (rapida p).1.mp (by omega)
      apply g.dvd_of_dvd_mul_left
      rw [←(rapida p).2 s,Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
      exact (ih (sitio p)).mp (by omega)
    intro u
    have s : x%2=1 := by have := dvd_trans (dvd_mul_right _ _) u;omega
    have w : 2^k∣U x+1 := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
      rw [(rapida p).2 s]
      exact dvd_mul_of_dvd_right u _
    rw [(rapida p).1.mpr s,(ih (sitio p)).mpr w,add_comm]

def coef (k : ℕ) := if k%2=0 then 3 else 6

theorem tres (k : ℕ) : (3*2^k)%9=coef k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,←mul_assoc]
    unfold coef at *
    split_ifs at * <;> omega

theorem cumple (k : ℕ) : (coef k*2^k)%9=3 ∧ 3≤coef k ∧ coef k≤6 := by
  have h := tres k
  unfold coef at *
  split_ifs at * <;> omega

theorem primero (p : Sitio x) (l : tiempo x k=k) : coef k*2^k≤x+1 := by
  obtain ⟨a,h⟩ := (minimo p k).mp l
  have d : 3∣a := ((by decide : Nat.Coprime 3 2).pow_right k).dvd_of_dvd_mul_left
    (by rw [←h];unfold Sitio at p;omega)
  have u : coef k≤a := by
    have s : a≠0 := by rintro rfl;omega
    have r := cumple k
    by_contra! t
    rw [show a=3 by omega,mul_comm] at h
    have := tres k
    unfold Sitio at p
    omega
  rw [h,mul_comm]
  exact Nat.mul_le_mul_left _ u

end CodexBElPrimerSitioDeTiempoMinimo
#print axioms CodexBElPrimerSitioDeTiempoMinimo.rapida
#print axioms CodexBElPrimerSitioDeTiempoMinimo.minimo
#print axioms CodexBElPrimerSitioDeTiempoMinimo.tres
#print axioms CodexBElPrimerSitioDeTiempoMinimo.cumple
#print axioms CodexBElPrimerSitioDeTiempoMinimo.primero
