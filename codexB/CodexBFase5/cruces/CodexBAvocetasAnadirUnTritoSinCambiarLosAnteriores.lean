import CodexBAvocetasLaListaCubreUnTramoMayor

/- Codex B · R1285 · Avocetas. Toda firma admite un paso impar adicional al principio. Aumentan en uno la altura y el peso y se conservan los tritos previos de la salida. -/
namespace CodexBAvocetasAnadirUnTritoSinCambiarLosAnteriores
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso elige sube limite)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil estreno)
open CodexBAvocetasDosAntecesoresDelPisoInferior (Pendiente Reducida)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen inicio crece recorta_resto)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico domina umbral alcanza extremos)
open CodexBAvocetasElMaximoEnLaAlturaDelResto (escala)
open CodexBAvocetasElResponsableTambienEsPregunta (Record entra origen_maximo)
open CodexBAvocetasUnMaximoSinEmpates (unidad no_iguales)
open CodexBAvocetasUnFinalCortoParaElMaximo (potencia)
open CodexBAvocetasDeUnaColumnaBinariaATres (preimagen)
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas nuevas exacta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

theorem trito (d i : ℕ) : ∃b, b≤2 ∧ 2*(i+2^d*b)%3=1 := by
  have v := unidad d
  by_cases p : 2*i%3=1
  · exact ⟨0,by decide,by simpa using p⟩
  by_cases q : 2*(i+2^d)%3=1
  · exact ⟨1,by decide,by simpa using q⟩
  exact ⟨2,by decide,by omega⟩

theorem levanta (f : Firma d i w y) :
    ∃j z, Firma (d+1) j (w+1) z ∧ z%3^w=y := by
  obtain ⟨b,l,g⟩ := trito d i
  have a := f.bajo
  have r : 2^d*b≤2^d*2 := Nat.mul_le_mul_left _ l
  have p : 0< i+2^d*b := by omega
  obtain ⟨_,t,h⟩ := preimagen (k:=0) p (by omega : i+2^d*b<3*2^d) g
  rw [show 2^(0+1)=2 by rfl] at t h
  rw [←pow_succ'] at t
  have o : (2*(i+2^d*b)/3)%2=1 := by omega
  have e := Salidas.paso (i+2^d*b) (Or.inr ⟨o,h⟩)
  refine ⟨_,y+3^w*b,⟨t,?_,?_⟩,?_⟩
  · rw [peso,o,e,(alzar ..).2,f.cuenta,add_comm]
  · rw [iterar,e,baja f]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (limite f)]

theorem muchos (f : Firma d i w y) (r : ℕ) :
    ∃j z, Firma (d+r) j (w+r) z ∧ z%3^w=y := by
  induction r with
  | zero => exact ⟨i,y,f,Nat.mod_eq_of_lt (limite f)⟩
  | succ r ih =>
    obtain ⟨j,z,g,t⟩ := ih
    obtain ⟨a,b,q,m⟩ := levanta g
    exact ⟨a,b,q,by rw [←Nat.mod_mod_of_dvd b (pow_dvd_pow 3 (Nat.le_add_right w r)),m,t]⟩

end CodexBAvocetasAnadirUnTritoSinCambiarLosAnteriores
#print axioms CodexBAvocetasAnadirUnTritoSinCambiarLosAnteriores.trito
#print axioms CodexBAvocetasAnadirUnTritoSinCambiarLosAnteriores.levanta
#print axioms CodexBAvocetasAnadirUnTritoSinCambiarLosAnteriores.muchos
