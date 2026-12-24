import CodexBElGiroDeCuarentaYSiete

/- Codex B · R325. Las dos lecturas siguen el mismo dibujo. Sus coordenadas al entrar en las rachas guardan la proporción 47 a 14. -/
namespace CodexBLaParejaCuarentaYSieteYSiete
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y p a b c n i j k r L P w t : ℕ} {d e : ℤ}
set_option maxHeartbeats 2400000

theorem tramo_final (g : 261*3^p+1=32*t) :
    Igual (rama 47 p) (rama 7 p) (p+3) ∧
    (U^[p+3] (rama 47 p))%9=2 ∧ (U^[p+3] (rama 7 p))%9=8 ∧
    D (U^[p+3] (rama 47 p))=47*t ∧ D (U^[p+3] (rama 7 p))=14*t := by
  obtain ⟨_,a,b,c⟩ := sube (by decide : 0<47) p
  obtain ⟨_,d,e,f⟩ := sube (by decide : 0<7) p
  obtain ⟨a₀,a₁,r,s⟩ := dos b (by omega)
  obtain ⟨b₀,b₁,u,v⟩ := dos e (by omega)
  obtain ⟨a₂,h,j⟩ := doble r (by omega)
  obtain ⟨b₂,_,m,o⟩ := primer_paso u (by omega)
  have l : Igual (rama 47 p) (rama 7 p) (p+3) := by
    intro i t₀
    by_cases w : i<p
    · rw [a i w,d i w]
    have q : i=p ∨ i=p+1 ∨ i=p+2 := by omega
    rcases q with rfl|rfl|rfl
    · rw [a₀,b₀]
    · rw [Function.iterate_succ_apply',Function.iterate_succ_apply',a₁,b₁]
    simp only [Function.iterate_succ_apply',a₂,b₂]
  refine ⟨l,?_⟩
  simp only [Function.iterate_succ_apply']
  have u₀ := (tamano (.inl h)).2.2
  have v₀ := (tamano (.inr m)).2.2
  exact ⟨h,m,by omega,by omega⟩

theorem rachas (r B : ℕ) :
    ∃ p≥B, Sitio (rama 47 p) ∧ Sitio (rama 7 p) ∧
      Igual (rama 47 p) (rama 7 p) (p+3+r) ∧
      DosTramos (rama 47 p) p (p+3) r ∧ DosTramos (rama 7 p) p (p+3) r ∧
      14*D (U^[p+3] (rama 47 p))=47*D (U^[p+3] (rama 7 p)) := by
  let n := (5*r+1)/2
  obtain ⟨p,l,t,h⟩ := eleva_menos (n+2) B
  rw [show n+2+3=5+n by omega,pow_add,mul_assoc,show (2:ℕ)^5=32 by decide] at h
  obtain ⟨m,a,b,u,v⟩ := tramo_final h
  have c : Racha (U^[p+3] (rama 47 p)) r := by
    apply (cadena (.inl a)).mpr
    unfold costo
    rw [a,ite_eq_left rfl,u]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have f : Racha (U^[p+3] (rama 7 p)) r := by
    apply (cadena (.inr b)).mpr
    rw [v]
    exact dvd_trans (pow_dvd_pow 2 (by unfold costo n;split <;> omega :
      costo (U^[p+3] (rama 7 p)) r≤n)) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨r₁,r₂,_⟩ := sube (by decide : 0<47) p
  obtain ⟨s₁,s₂,_⟩ := sube (by decide : 0<7) p
  refine ⟨p,l,.inr r₁,.inr s₁,?_,⟨fun i z=>by rw [r₂ i z];decide,c⟩,
    ⟨fun i z=>by rw [s₂ i z];decide,f⟩,by rw [u,v];ring⟩
  intro j k
  by_cases e : j<p+3
  · exact m j e
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p+3≤j)
  rw [add_comm (p+3),Function.iterate_add_apply,c i (by omega),
    Function.iterate_add_apply,f i (by omega)]

end CodexBLaParejaCuarentaYSieteYSiete
#print axioms CodexBLaParejaCuarentaYSieteYSiete.tramo_final
#print axioms CodexBLaParejaCuarentaYSieteYSiete.rachas
