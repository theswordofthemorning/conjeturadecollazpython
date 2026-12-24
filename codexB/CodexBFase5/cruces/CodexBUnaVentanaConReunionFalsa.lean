import CodexBLaParejaCuarentaYSieteYSiete

/- Codex B · R326. Ni para la mera existencia de un contacto dentro del cuadrado basta usar tantos símbolos como bits más una constante. -/
namespace CodexBUnaVentanaConReunionFalsa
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
open CodexBRelojDeLosTres (recorta)
open CodexBEncuentroTrasElAscenso (doble cuatro)
open CodexBDosRamasQueSubenJuntas (asciende)
open CodexBElGiroDeCuarentaYSiete (rama eleva_menos sube dos)
open CodexBElPasoALaRacha (DosTramos impide)
open CodexBLaParejaCuarentaYSieteYSiete (rachas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y p a b c n i j k r L P w t : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

theorem tam (p : ℕ) :
    2^(p+8)≤rama 47 p ∧ rama 47 p<2^(p+9) ∧
    2^(p+5)≤rama 7 p ∧ rama 7 p<2^(p+6) := by
  unfold rama
  rw [pow_add,pow_add,pow_add,pow_add]
  have := Nat.two_pow_pos p
  omega

theorem ventanas (c B : ℕ) :
    ∃ p≥B, Sitio (rama 47 p) ∧ Sitio (rama 7 p) ∧
      Igual (rama 47 p) (rama 7 p) (p+9+c) ∧
      ¬Alcanza (rama 47 p) (rama 7 p) (p+9+c) := by
  obtain ⟨p,l,s,t,h,a,b,e⟩ := rachas (9+c) B
  exact ⟨p,l,s,t,fun i m=>h i (by omega),impide s t a b (by omega) (by omega)
    (by omega) (by omega) e⟩

theorem falla (c B : ℕ) : ∃ w>B, ∃ x y, Sitio x ∧ Sitio y ∧
    2^(w-1)≤x ∧ x<2^w ∧ 2^(w-4)≤y ∧ y<2^(w-3) ∧
    Igual x y (w+c) ∧ Ve x y (w+c) ∧ ¬Alcanza x y (w+c) := by
  obtain ⟨p,l,s,t,h,f⟩ := ventanas c B
  obtain ⟨a,b,d,e⟩ := tam p
  exact ⟨p+9,by omega,_,_,s,t,a,b,d,e,h,⟨0,0,Nat.zero_le _,Nat.zero_le _,h⟩,f⟩

end CodexBUnaVentanaConReunionFalsa
#print axioms CodexBUnaVentanaConReunionFalsa.tam
#print axioms CodexBUnaVentanaConReunionFalsa.ventanas
#print axioms CodexBUnaVentanaConReunionFalsa.falla
