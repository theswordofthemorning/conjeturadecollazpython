import CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo

/- Codex B · R1820 · Avocetas. Todos los bloques regresan con plazo común, pero ningún periodo positivo gobierna la sucesión de tablas a partir de una fecha. -/
namespace CodexBAvocetasTodaLaListaVuelvePeroSinPeriodoComun
open Finset
open CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito (Grupo encadena)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase)
open CodexBAvocetasDosCortesNuevosEnCadaPaso (rejilla)
open CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion (Clave acuerdan acuerdo acota encuentra)
open CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha (Desde Exacta cuenta frecuente)
open CodexBAvocetasLaClaveBastaParaCopiarTodaLaTabla (Tabla misma)
open CodexBAvocetasCadaTablaPermiteRecuperarSuClave (exacta cuenta_tablas)
open CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo (bloque juntar lectura_completa equivalente tres cuenta_bloques)
variable {h i j k n p q r s t B H L P : ℕ}
variable {X : Type}

theorem todos {f : ℕ → X} (e : Exacta B h f) :
    ∃L,∀p,B≤p → ∀n,∃q,n≤q ∧ q<n+L ∧ B≤q ∧ f q=f p := by
  classical
  choose z w using fun θ : {θ // θ∈rejilla h}=>encuentra θ.property
  refine ⟨B+(rejilla h).attach.sup z,fun p l n=>?_⟩
  obtain ⟨θ,t,u⟩ := acota h p
  obtain ⟨q,a,b,c⟩ := w ⟨θ,t⟩ (n+B)
  have d := le_sup (f:=z) (mem_attach _ ⟨θ,t⟩)
  refine ⟨q,by omega,by omega,by omega,(e _ _ (by omega) l).mpr (acuerdo.mpr ?_)⟩
  exact fun _ v=>(c _ v).symm.trans (u _ v)

theorem calendario (s : 3≤h) (r : 0<H) :
    ∃L,∀p,0<p → ∀n,∃q,n≤q ∧ q<n+L ∧ 0<q ∧ bloque h H q=bloque h H p :=
  todos (lectura_completa s r le_rfl)

theorem rompe {f : ℕ → X} (u : 0<P) (e : ∀p,B≤p → f (p+P)=f p) :
    (Desde B f).ncard≤P := by
  classical
  have t (j : ℕ) : ∃k<P,f (B+k)=f (B+j) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases lt_or_ge j P with a|a
      · exact ⟨j,a,rfl⟩
      obtain ⟨k,l,v⟩ := ih (j-P) (by omega)
      exact ⟨k,l,v.trans (by rw [←e (B+(j-P)) (by omega),show B+(j-P)+P=B+j by omega])⟩
  let S := (range P).image fun j=>f (B+j)
  have c : Desde B f ⊆ (↑S : Set X) := by
    rintro _ ⟨p,l,rfl⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    obtain ⟨k,a,b⟩ := t j
    exact mem_image.mpr ⟨k,mem_range.mpr a,b⟩
  have a := Set.ncard_le_ncard c S.finite_toSet
  rw [Set.ncard_coe_finset] at a
  exact a.trans (card_image_le.trans (card_range _).le)

theorem sin_periodo (s : 3≤h) (u : 0<P) (B : ℕ) :
    ∃p,B≤p ∧ Tabla h (p+P)≠Tabla h p := by
  by_contra! e
  have z : ∀p,B+1≤p → bloque h P (p+P)=bloque h P p := by
    intro p l
    funext j
    rw [bloque,bloque,show p+P+j.val=p+j.val+P by omega,e _ (by omega)]
  have b := rompe u z
  rw [cuenta_bloques s u (by omega)] at b
  omega

end CodexBAvocetasTodaLaListaVuelvePeroSinPeriodoComun
#print axioms CodexBAvocetasTodaLaListaVuelvePeroSinPeriodoComun.todos
#print axioms CodexBAvocetasTodaLaListaVuelvePeroSinPeriodoComun.calendario
#print axioms CodexBAvocetasTodaLaListaVuelvePeroSinPeriodoComun.rompe
#print axioms CodexBAvocetasTodaLaListaVuelvePeroSinPeriodoComun.sin_periodo
