import CodexBAvocetasInfinitosPlanosRepetidosEnUnSoloPadre
import CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad
import CodexBAvocetasCuandoEsPosibleRepetirElPlanoEntero

/- Codex B · R2132 · Avocetas. Por encima del borde, un corte sin
socio libre se certifica también por precio comprobando las bajadas
de un intervalo finito. En los cortes elegidos ocupa hasta trece sitios. -/
namespace CodexBAvocetasTreceVecinosParaDescartarElPrecio
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasElSumandoDeLaColumna (identidad)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre niega)
open CodexBAvocetasUnaPrimeraBajadaDelSocioRecortaSuReloj (Record setecientos)
open CodexBAvocetasTodasLasEsquinasPasanPorUnSoloDestino (Alto)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro)

def Corta (x J H : ℕ) :=
  ∀y≥x,3^peso J x*y < 2^J*iterar J x → ∃i≤H,iterar i y < x

variable {x y J H k : ℕ}

theorem precio (p : 0<y) (e : iterar k y=iterar J x)
    (a : 2^k*3^peso J x < 2^J*3^peso k y) :
    3^peso J x*y < 2^J*iterar J x := by
  apply lt_of_mul_lt_mul_left _ (show 0≤2^k from Nat.zero_le _)
  calc
    _ = 2^k*3^peso J x*y := by ring
    _ < 2^J*3^peso k y*y := Nat.mul_lt_mul_of_pos_right a p
    _ ≤ 2^J*(2^k*iterar k y) := by
        rw [mul_assoc,identidad]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    _ = 2^k*(2^J*iterar J x) := by rw [e];ring

theorem ninguna (p : borde (J+H)<x) (b : Corta x J (J+H))
    (l : ∀K,Libre x J K) (k : ℕ) : ¬Mejor x J k := by
  by_cases t : k≤J+H
  · exact niega (l _) t p
  rintro ⟨y,e,f⟩
  have a : x≤y := le_of_not_gt fun r=>l k k le_rfl ⟨y,r,e⟩
  have q : 0<y := by omega
  rcases f with z|z
  · obtain ⟨i,h,g⟩ := b y a (precio q e z)
    exact l (k-i) (k-i) le_rfl ⟨_,g,by rw [←sumar,Nat.add_sub_of_le (by omega : i≤k),e]⟩
  exact z.2.not_ge a

theorem concreto (c : Record x 722) (p : 2<x) (v : Alto x J)
    (t : J≤721) (h : ¬Dentro x J 721)
    (a : borde 721<x) (b : Corta x J 721) (k : ℕ) : ¬Mejor x J k := by
  have z := setecientos c p v h
  have f : ∀K,Libre x J K := fun K i u e=>z K ⟨J,le_rfl,i,u,e⟩
  exact ninguna (H:=721-J) (by rwa [Nat.add_sub_of_le t])
    (by rwa [Nat.add_sub_of_le t]) f k

end CodexBAvocetasTreceVecinosParaDescartarElPrecio
#print axioms CodexBAvocetasTreceVecinosParaDescartarElPrecio.precio
#print axioms CodexBAvocetasTreceVecinosParaDescartarElPrecio.ninguna
#print axioms CodexBAvocetasTreceVecinosParaDescartarElPrecio.concreto
