import CodexBAvocetasElRecorridoEnLaMismaMitad

/- Codex B · R944 · Avocetas. Con denominador reducido 3^(k+1) hay 4·3^k numeradores posibles. Todos admiten la vuelta formal de m pasos si 2·3^k divide m. En caso contrario ninguno. El denominador uno sólo admite la posición uno. -/
namespace CodexBAvocetasElCatalogoExactoDeFracciones
open CodexBAvocetasCincoReglasParaSeguirUnFallo (Legal mueve)
open CodexBAvocetasContarLasGananciasDeTritos (gana)
open CodexBAvocetasLaFraccionDeUnaExcepcion (suma afin)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasElOrdenCompletoDelDos (divide_orden)
open CodexBVentanaTernaria (largo periodo)
variable {x y z a b c d i j k m n p w D : ℕ} {e : Fin 5} {S : ℕ → ℕ}

open CodexBAvocetasLosTresDigitosDeUnaVuelta (Dentro Flecha siguiente elige)

open CodexBAvocetasElRecorridoEnLaMismaMitad (Ruta Vuelta suficiente necesario)
open Finset

def candidatos (k : ℕ) := (range (4*3^k)).image (fun i=>3*(i/2)+i%2+1)

theorem cuenta (k : ℕ) : (candidatos k).card=4*3^k := by
  rw [candidatos,card_image_of_injOn,card_range]
  intro x _ y _ h
  dsimp at h
  omega

theorem aparece : a∈candidatos k ↔ Dentro (3^(k+1)) a ∧ Nat.Coprime (3^(k+1)) a := by
  rw [Nat.coprime_pow_left_iff (by omega : 0<k+1),Nat.Prime.coprime_iff_not_dvd
    (by decide : Nat.Prime 3),Nat.dvd_iff_mod_eq_zero,Dentro,pow_succ']
  unfold candidatos
  constructor
  · intro h
    obtain ⟨i,c,rfl⟩ := mem_image.mp h
    have l := mem_range.mp c
    omega
  rintro ⟨p,q⟩
  refine mem_image.mpr ⟨2*(a/3)+(a%3-1),mem_range.mpr (by omega),?_⟩
  omega

theorem exacta (a k m : ℕ) :
    (Nat.Coprime (3^(k+1)) a ∧ Vuelta (3^(k+1)) a m) ↔
      a∈candidatos k ∧ 2*3^k∣m := by
  constructor
  · rintro ⟨p,h⟩
    have l := divide_orden (necesario h p)
    obtain ⟨_,t,rfl,_⟩ := h
    exact ⟨aparece.mpr ⟨t.1 0,p⟩,l⟩
  rintro ⟨p,⟨r,t⟩⟩
  obtain ⟨v,q⟩ := aparece.mp p
  refine ⟨q,suficiente (impar_D _) v ?_⟩
  rw [t,pow_mul]
  simpa only [one_pow,largo] using (periodo k).pow r

theorem uno (a m : ℕ) : Vuelta 1 a m ↔ a=1 := by
  constructor
  · rintro ⟨S,t,rfl,_⟩
    have c := t.1 0
    unfold Dentro at c
    omega
  rintro rfl
  exact suficiente (by decide) (by unfold Dentro;omega) (by simp [Nat.ModEq];omega)

end CodexBAvocetasElCatalogoExactoDeFracciones
#print axioms CodexBAvocetasElCatalogoExactoDeFracciones.cuenta
#print axioms CodexBAvocetasElCatalogoExactoDeFracciones.aparece
#print axioms CodexBAvocetasElCatalogoExactoDeFracciones.exacta
#print axioms CodexBAvocetasElCatalogoExactoDeFracciones.uno
