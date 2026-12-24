import CodexBAvocetasUnaLetraSeparaLosDosCortesQueSeAnaden

/- Codex B · R1804 · Avocetas. Una palabra de h letras describe una celda entera. Cada celda aparece con espera acotada. -/
namespace CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa distinta)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango)
open CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes (pausa doble paso siempre estrecha)
open CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito (Grupo extremos derecha encadena entorno)
open CodexBAvocetasMoverTodosLosCortesAUnaFechaAnterior (Valida)
open Finset
variable {h i j k l m n p q r s t B H L : ℕ}
variable {α β θ η ω : ℚ}
variable {F : Finset ℚ}
open CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi (Limpia uno quintos rev marcha conserva)
open CodexBAvocetasDosCortesNuevosEnCadaPaso (retrocede recupera siguiente distinto rejilla estan limpia origen tamano)
open CodexBAvocetasUnaLetraSeparaLosDosCortesQueSeAnaden (letra letra_cero letra_baja caracter umbral equivale)

def Clave (h p q : ℕ) := ∀j<h,letra (fase (p+j))=letra (fase (q+j))
def codigo (h p : ℕ) (j : Fin h) := letra (fase (p+j.val))

theorem acuerdan : Clave h p q ↔ codigo h p=codigo h q := by
  refine ⟨fun t=>funext fun j=>t j.val j.isLt,?_⟩
  exact fun t j v=>congrFun t ⟨j,v⟩

theorem guia : Clave (h+1) p q ↔ letra (fase p)=letra (fase q) ∧ Clave h (p+1) (q+1) := by
  constructor
  · intro e
    refine ⟨by simpa using e 0 (by omega),fun j l=>?_⟩
    rw [show p+1+j=p+(j+1) by omega,show q+1+j=q+(j+1) by omega]
    exact e _ (by omega)
  rintro ⟨t,e⟩ (j|j) l
  · exact t
  rw [show p+j.succ=p+1+j by omega,show q+j.succ=q+1+j by omega]
  exact e j (by omega)

theorem acuerdo : Clave h p q ↔ Grupo (rejilla h) (fase p) (fase q) := by
  induction h generalizing p q with
  | zero =>
    constructor
    · intro _ u v
      rw [rejilla,mem_singleton] at v
      rw [v]
      exact iff_of_true (rango p).2 (rango q).2
    exact fun _ j s=>(Nat.not_lt_zero j s).elim
  | succ h ih =>
    rw [guia,ih,equivale (rango p) (rango q),siguiente,siguiente]

theorem acota (h p : ℕ) : ∃θ∈rejilla h,Grupo (rejilla h) θ (fase p) := by
  obtain ⟨θ,t,_,u⟩ := derecha (rejilla h) (rango p).1 (rango p).2
  rw [extremos,mem_filter,mem_insert] at t
  exact ⟨θ,t.1.elim (fun e=>e.symm ▸ origen h) id,fun _ v=>(u _ v).symm⟩

theorem encuentra (v : θ∈rejilla h) :
    ∃H,∀n,∃p,n≤p ∧ p<n+H ∧ Grupo (rejilla h) θ (fase p) :=
  entorno _ (estan v).1 (estan v).2

end CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion
#print axioms CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion.acuerdan
#print axioms CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion.guia
#print axioms CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion.acuerdo
#print axioms CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion.acota
#print axioms CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion.encuentra
