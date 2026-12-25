import CodexBAvocetasDosReglasPorNivelBastanParaAcotarLaProfundidad

/- Codex B · R2150 · Avocetas. Tener un catálogo finito en una
cola equivale a un reloj uniforme del rival en ella, a plazo del
origen fijado. Se dan cotas efectivas en los dos sentidos. -/
namespace CodexBAvocetasUnPresupuestoDeReglasAcotaTodosLosRelojes
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad (exacta)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre)
open CodexBAvocetasSepararUnCatalogoEnTresListas (Cubre sitio Alguna)
open CodexBAvocetasUnaPruebaFinitaParaCualquierCola (K rango cola)
open CodexBAvocetasDosReglasPorNivelBastanParaAcotarLaProfundidad (Nivel cabe cubre)

def Uniforme (x D U H : ℕ) := ∃B,∀t≥B,¬Libre (sitio x D U t) D H
variable {x D U t n m H : ℕ}

theorem sitio_alto (x D U : ℕ) (l : H<t) : H<sitio x D U t := by
  have a : 0<modulo D U := by unfold modulo; positivity
  exact l.trans_le ((Nat.le_mul_of_pos_left t a).trans (Nat.le_add_left ..))

theorem salta (x D U r m q : ℕ) :
    sitio (sitio x D U r) D (U+m) q=sitio x D U (r+3^m*q) := by
  unfold sitio modulo
  rw [pow_add]
  ring

theorem nivel (u : 0<U) : Nivel x D U m ↔ Uniforme x D U (D+K (U+m)) := by
  have p : 0<U+m := by omega
  constructor
  · intro h
    refine ⟨borde (D+K (U+m))+1,fun t l=>?_⟩
    have b := sitio_alto x D U (show borde (D+K (U+m))<t from l)
    apply (exacta b (rango p)).mp
    have g : borde (D+K (U+m))<sitio (sitio x D U t) D (U+m) 0 := by
      simpa only [sitio,mul_zero,add_zero] using b
    have z := (cola p g).mp (h t)
    simpa only [sitio,mul_zero,add_zero] using z
  rintro ⟨B,h⟩ r
  let q := B+borde (D+K (U+m))+1
  have a : q≤3^m*q := Nat.le_mul_of_pos_left _ (by positivity)
  have l : B ≤ r+3^m*q := by unfold q at *;omega
  have b := sitio_alto x D U (show borde (D+K (U+m))<r+3^m*q by unfold q at *;omega)
  refine ⟨q,?_⟩
  rw [salta]
  exact (exacta b (rango p)).mpr (h _ l)

theorem de_reglas (u : 0<U) (h : Cubre x D U n) :
    Uniforme x D U (D+K (U+(n-1)/2)) :=
  (nivel u).mp (cabe h (by omega))

theorem de_reloj (u : 0<U) (h : Uniforme x D U H) (t : H≤D+K (U+m)) :
    Cubre x D U (3^m) := by
  apply cubre
  apply (nivel u).mpr
  obtain ⟨B,p⟩ := h
  exact ⟨B,fun q l g=>p q l (fun i a=>g i (a.trans t))⟩

theorem existe (u : 0<U) :
    (∃n,Cubre x D U n) ↔ ∃H,Uniforme x D U H := by
  constructor
  · rintro ⟨n,g⟩
    exact ⟨_,de_reglas u g⟩
  rintro ⟨H,g⟩
  have l : H≤K (U+H) := by
    by_contra! a
    have b := (rango (show 0<U+H by omega)).2
    have c : 2^H≤(3:ℕ)^(U+H) :=
      (Nat.pow_le_pow_left (by decide : 2≤3) H).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact b.not_ge ((Nat.pow_le_pow_right (by decide) a).trans c)
  exact ⟨_,de_reloj u g (m:=H) (by omega)⟩

end CodexBAvocetasUnPresupuestoDeReglasAcotaTodosLosRelojes
#print axioms CodexBAvocetasUnPresupuestoDeReglasAcotaTodosLosRelojes.sitio_alto
#print axioms CodexBAvocetasUnPresupuestoDeReglasAcotaTodosLosRelojes.salta
#print axioms CodexBAvocetasUnPresupuestoDeReglasAcotaTodosLosRelojes.nivel
#print axioms CodexBAvocetasUnPresupuestoDeReglasAcotaTodosLosRelojes.de_reglas
#print axioms CodexBAvocetasUnPresupuestoDeReglasAcotaTodosLosRelojes.de_reloj
#print axioms CodexBAvocetasUnPresupuestoDeReglasAcotaTodosLosRelojes.existe
