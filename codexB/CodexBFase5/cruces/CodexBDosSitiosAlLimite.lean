import CodexBEncuentroTrasElAscenso

/- Codex B · R321. Con w+c cifras dos sitios de w bits pueden verse iguales. La primera reunión llega en la posición w−3. -/
namespace CodexBDosSitiosAlLimite
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBDosRamasQueSubenJuntas (ala natural tipo inicial primer_paso tramo cifra_d disjuntas)
open CodexBNingunMargenConstante (eleva)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBOchoFilas (origen concreta)
open Salidas (T iterar sumar)
open CodexBEncuentroTrasElAscenso (pareja)
open CodexBTriangulacionDeTodasLasRamas (Ve Alcanza)
open CodexBMismoViajeEnCincoLetras (visita identidad)
open CodexBPalabrasDeCincoLetras (avanza)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y p a b c n i j k r L P w t : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

theorem tam (p : ℕ) :
    2^(p+3)≤ala p ∧ ala p<2^(p+4) ∧ 2^(p+4)≤ala (p+1) ∧ ala (p+1)<2^(p+5) := by
  have a := natural p
  have b := natural (p+1)
  rw [pow_succ] at b
  rw [pow_add,pow_add,pow_add]
  have := Nat.two_pow_pos p
  omega

theorem impar (p : ℕ) : 3^p%2=1 := by
  induction p with
  | zero => decide
  | succ t ih => rw [pow_succ,Nat.mul_mod,ih]

theorem tarde (p : ℕ) : ¬Alcanza (ala p) (ala (p+1)) (p+1) := by
  rintro ⟨i,j,l,r,e⟩
  by_cases g : i≤p
  · exact disjuntas g r e
  have a := (tramo p le_rfl).2
  have b := (tramo (p+1) r).2.1
  rw [show i=p+1 by omega,Function.iterate_succ_apply'] at e
  have f := a.2
  rw [Nat.sub_self,pow_zero,mul_one] at f
  have w : U^[p] (ala p)%2=0 := by
    have u := impar p
    omega
  have v : U^[p] (ala p)%4=2 ∨ U^[p] (ala p)%4=0 := by omega
  rcases v with h|h
  · have s := (CodexBEncuentroTrasElAscenso.doble a.1 h).2.1
    omega
  have s := CodexBEncuentroTrasElAscenso.cuatro a.1 (by omega)
  omega

theorem ajustado (c B : ℕ) : ∃ w>B, ∃ x y, Sitio x ∧ Sitio y ∧
    2^(w-2)≤x ∧ x<2^(w-1) ∧ 2^(w-1)≤y ∧ y<2^w ∧
    Igual x y (w+c) ∧ ¬Alcanza x y (w-4) ∧
    Alcanza x y (w-3) ∧ Identicos x y := by
  obtain ⟨p,l,g,h⟩ := pareja (c+4) B
  obtain ⟨a,b,e,f⟩ := tam p
  refine ⟨p+5,by omega,ala p,ala (p+1),inicial p,inicial (p+1),a,b,e,f,?_,
    tarde p,⟨p+1,p+2,by omega,le_rfl,h⟩,
    (identidad (inicial p) (inicial (p+1))).mpr ⟨_,_,h⟩⟩
  rwa [show p+5+c=p+1+(c+4) by omega]

end CodexBDosSitiosAlLimite
#print axioms CodexBDosSitiosAlLimite.tam
#print axioms CodexBDosSitiosAlLimite.impar
#print axioms CodexBDosSitiosAlLimite.tarde
#print axioms CodexBDosSitiosAlLimite.ajustado
