import CodexBAvocetasLasGuiasEnElCentroDeUnIntervaloQueSeReune

/- Codex B · R2087 · Avocetas. El fallo de un reloj rival equivale a retrasos sobre progresiones ya resueltas por Gao, incluso en la misma casilla y en el mismo resto adicional. -/
namespace CodexBAvocetasElRelojFallaInclusoEnProgresionesConReunion
open Salidas (iterar)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (Ras)
open CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna (Dos paso)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro crece)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes (rectangulo)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos)
open CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes (protegido)
open CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres (inicio localizada)
open CodexBAvocetasUnSoloRestoDeUnaCasillaDecideElPlazoRival (restringe)
open CodexBAvocetasLasGuiasEnElCentroDeUnIntervaloQueSeReune (Centro vecindad)

def Tardias (a s m z R H : ℕ) : Prop :=
  ∀d B : ℕ,∃x b K : ℕ,0<b ∧ H<K ∧ ∀t : ℕ,
    let n := x+b*t
    B<n ∧ n≡z [MOD m] ∧ (∃j,n=a+s*j) ∧ Ras d n ∧
    Centro n (R+1) K ∧ ¬Dentro n d H

variable {a D L m R H z n K : ℕ}

theorem vecino (g : Centro n (R+1) K) :
    0<n-1 ∧ n-1<n ∧ iterar K (n-1)=iterar K n := by
  obtain ⟨v,f⟩ := g
  exact ⟨by omega,by omega,f _ (by omega) (by omega)⟩

theorem tarde (ha : Dos D L a) (p : 0<m) (h : Nat.Coprime 6 m)
    (z R H : ℕ) : Tardias a (paso D L) m z R H ↔ ¬Plazos H := by
  constructor
  · intro w q
    obtain ⟨d,B,g⟩ := restringe q a (paso D L) m z
    obtain ⟨x,b,K,_,_,f⟩ := w d B
    obtain ⟨l,v,j,u,_,r⟩ := f 0
    exact r (g _ l v j u)
  intro e d B
  obtain ⟨x,b,K,l,f⟩ := vecindad ha p h (max d H) (H+1) z (max B (borde H)) (R+1)
  have falla (t : ℕ) : ¬Dentro (x+b*t) (max d H) H := by
    obtain ⟨v,u,_⟩ := f t
    exact rectangulo (fun j=>e ((exacto H).1.mpr j)) u.1 u.2 ((le_max_right ..).trans_lt v)
  refine ⟨x,b,K,l,?_,fun t=>?_⟩
  · apply lt_of_not_ge
    intro k
    obtain ⟨_,menor,eq⟩ := vecino (f 0).2.2.2.2
    exact falla 0 ⟨K,k.trans (le_max_right ..),K,k,_,menor,eq⟩
  · obtain ⟨v,u,c,j,g⟩ := f t
    exact ⟨(le_max_left ..).trans_lt v,c,j,fun i a=>u.1 i (a.trans (le_max_left ..)),g,
      fun r=>falla t (crece r (le_max_left ..) le_rfl)⟩

theorem dentro_de_la_casilla (p : 0<m) (h : Nat.Coprime 6 m) (z R : ℕ) :
    Tardias inicio (paso 389 26) m z R 108013 :=
  (tarde localizada p h z R 108013).mpr protegido.1

end CodexBAvocetasElRelojFallaInclusoEnProgresionesConReunion
#print axioms CodexBAvocetasElRelojFallaInclusoEnProgresionesConReunion.vecino
#print axioms CodexBAvocetasElRelojFallaInclusoEnProgresionesConReunion.tarde
#print axioms CodexBAvocetasElRelojFallaInclusoEnProgresionesConReunion.dentro_de_la_casilla
