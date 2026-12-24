import CodexBAvocetasLaLongitudQueExigeUnCatalogo

/- Codex B · R1514 · Avocetas. Dado un número de estados hay un intervalo inicial que ningún lector en esa base con tan pocos estados puede acertar, aun si cambia con el intervalo. -/
namespace CodexBAvocetasElTamanoDeLosLectoresNoSeEstabiliza
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLosRestosDeUnLectorFinito (Finito)
open CodexBAvocetasLaCotaDelLectorConHuecos (valores acepta)
open CodexBAvocetasNingunNucleoFinito (no_finito)
open Finset
variable {a b d i j k m n p q r s t x y z B K L M N Q : ℕ}
variable {f₀ g₀ : ℕ → Prop} {R₀ S₀ : Finset (ℕ → Prop)}
open CodexBAvocetasLasConsultasConParteAltaPositiva (Caben finito no_caben corta)
open CodexBAvocetasLosRestosAlLeerDesdeLasUnidades (Bajas)
open CodexBAvocetasLosRestosAlLeerDesdeLaCifraMayor (Altas)
open CodexBAvocetasLasDosDireccionesDelLector (Lee catalogo)
open CodexBAvocetasColeccionesDeRestosDistintos (Resto grande cero)
open CodexBAvocetasUnaVentanaDistingueLasRespuestas (uniforme Distingue distingue)
open CodexBAvocetasLaLongitudQueExigeUnCatalogo (Acierta ventana cota)

theorem obliga (p : 0<b) (h : ¬Finito b f₀) (s : ℕ) :
    ∃N,∀g₀ : ℕ → Prop,Acierta f₀ g₀ N → ∀m,Caben b g₀ m → s≤m := by
  obtain ⟨R,u,t⟩ := grande h s
  obtain ⟨Q,l⟩ := distingue t
  obtain ⟨N,v⟩ := ventana p t Q
  refine ⟨N,?_⟩
  rintro g a m ⟨S,w,z⟩
  rw [←u]
  apply le_trans _ w
  apply cota l
  intro f x
  obtain ⟨k,r,c,i⟩ := v g a f x
  obtain ⟨y,b',j⟩ := z k r c
  exact ⟨y,b',fun n e q=>(i _ e q).trans (j _ e).symm⟩

theorem finito (p : 1<b) (t : 0<d) (s : ℕ) :
    ∃N,∀M≥N,∀g₀ : ℕ → Prop,Acierta (Solo d) g₀ M → ∀m,Lee b g₀ m → s<m := by
  have a : 0<b := by omega
  have h : ¬Finito b (Solo d) := no_finito p t (fun _ _=>Iff.rfl)
  obtain ⟨N,u⟩ := obliga a h (2^s+1)
  refine ⟨N,fun M x g z m l=>?_⟩
  have v := u g (fun n r q=>z n r (q.trans_le x)) _ (catalogo a l)
  exact lt_of_not_ge fun w=>v.not_gt
    (Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide : 0<2) w))

end CodexBAvocetasElTamanoDeLosLectoresNoSeEstabiliza
#print axioms CodexBAvocetasElTamanoDeLosLectoresNoSeEstabiliza.obliga
#print axioms CodexBAvocetasElTamanoDeLosLectoresNoSeEstabiliza.finito
