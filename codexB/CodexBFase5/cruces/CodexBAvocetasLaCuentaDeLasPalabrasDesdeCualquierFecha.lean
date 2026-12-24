import CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion

/- Codex B · R1805 · Avocetas. Una observación que distingue exactamente las claves de largo h toma 2h+1 valores desde cualquier fecha. -/
namespace CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha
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
open CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion (Clave acuerdan codigo guia acuerdo acota encuentra)

variable {X : Type}

def Desde (B : ℕ) (f : ℕ → X) : Set X := {x|∃p,B≤p ∧ f p=x}
def Exacta (B h : ℕ) (f : ℕ → X) :=
  ∀p q,B≤p → B≤q → (f p=f q ↔ Clave h p q)

theorem cuenta {f : ℕ → X} (e : Exacta B h f) :
    (Desde B f).ncard=2*h+1 := by
  have todo : ∀θ∈rejilla h,∃p,B≤p ∧ Grupo (rejilla h) θ (fase p) := by
    intro θ v
    obtain ⟨_,t⟩ := encuentra v
    obtain ⟨p,l,_,u⟩ := t B
    exact ⟨p,l,u⟩
  choose u l g using todo
  rw [←tamano,←Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun θ t=>f (u θ t))
  · exact fun θ t=>⟨u θ t,l θ t,rfl⟩
  · intro θ η v w z
    have a := acuerdo.mp ((e _ _ (l _ v) (l _ w)).mp z)
    have b := encadena (g _ v) a
    have c := encadena b (show Grupo (rejilla h) (fase (u η w)) η from fun _ t=>(g _ w _ t).symm)
    exact le_antisymm ((c _ w).mpr le_rfl) ((c _ v).mp le_rfl)
  · rintro _ ⟨p,t,rfl⟩
    obtain ⟨θ,v,x⟩ := acota h p
    refine ⟨θ,v,(e _ _ (l _ v) t).mpr (acuerdo.mpr ?_)⟩
    exact fun a b=>((g θ v a b).symm.trans (x a b))

theorem frecuente {f : ℕ → X} (e : Exacta B h f) (l : B≤p) :
    ∃H,∀n,∃q,n≤q ∧ q<n+H ∧ B≤q ∧ f q=f p := by
  obtain ⟨H,v⟩ := entorno (rejilla h) (rango p).1 (rango p).2
  refine ⟨B+H,fun n=>?_⟩
  obtain ⟨q,t,s,u⟩ := v (n+B)
  have m : B≤q := by omega
  exact ⟨q,by omega,by omega,m,((e _ _ l m).mpr (acuerdo.mpr u)).symm⟩

theorem palabras (B h : ℕ) : (Desde B (codigo h)).ncard=2*h+1 :=
  cuenta (fun _ _ _ _=>acuerdan.symm)

end CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha
#print axioms CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha.cuenta
#print axioms CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha.frecuente
#print axioms CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha.palabras
