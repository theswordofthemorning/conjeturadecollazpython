import CodexBImagenReal

/- Codex B · Las diferencias entre el registro abierto y la reunión
   real empiezan al cerrar un ciclo. Sucesivamente entra un nombre
   más pequeño y se retira el mínimo anterior de ese ciclo. -/
namespace CodexBCambiosCiclo
open Salidas CodexBPrimerExceso CodexBComponente CodexBListaCompleta
open CodexBComponenteAbierta CodexBSaldoCompleto CodexBVuelta CodexBEntrada
open CodexBUnionReal CodexBFila CodexBRecorrido CodexBCima IgualdadIdentitaria
variable {b c x y n m : ℕ}

def Cambio (b x : ℕ) := SaleDeLista b x ∧ Libre (b+1) x

theorem cambia (p : Admite y) (e : cima y=b+1) :
    J y≠L y ↔ Cambio b (L y) := by
  have f := retiro p e
  refine ⟨fun h=>⟨f,?_⟩,?_⟩
  · by_contra t
    exact h ((formula p e).trans (CodexBUnionReal.unico ⟨libre f.1,t⟩))
  rintro ⟨_,w⟩ g
  have l := (adm p).1
  have a : 0<J y := by omega
  have r := pierna p a
  rw [e,Nat.add_sub_cancel,g] at r
  exact r.2 w

theorem cambio_ciclo (h : Cambio b x) :
    ∃ n, Vuelta n ∧ 2*n≤b+1 ∧ raiz (b+1) (2*n)=x ∧ Identicos x n := by
  obtain ⟨n,u,t⟩ := atrapada h.2 h.1.2
  obtain ⟨l,v⟩ := en.mp u
  have g := (lados u).2.clase
  rw [t] at g
  exact ⟨_,v,l,t,identicos_trans g (identicos_symm (repite v).2)⟩

theorem repite_clase (h : Cambio b x) : Repite x := by
  obtain ⟨n,u,_,_,e⟩ := cambio_ciclo h
  exact (CodexBEntrada.clase (identicos_trans e (repite u).2)).mpr ⟨0,(repite u).1⟩

theorem en_fuga (p : Admite x) (f : ¬Repite x) : J x=L x := by
  by_contra e
  have a := (es_cima p.1).1
  have r := (cambia p (b:=cima x-1) (by omega)).mp e
  exact f ((CodexBEntrada.clase (CodexBRecorrido.mismo p)).mpr (repite_clase r))

theorem actual (h : Cambio b x) (q : Vuelta n) (e : Identicos x n) :
    2*n≤b+1 ∧ raiz (b+1) (2*n)=x := by
  obtain ⟨m,v,l,s,d⟩ := cambio_ciclo h
  have g := unico_en_clase v q (identicos_trans (identicos_symm d) e)
  subst m
  exact ⟨l,s⟩

theorem relevo (h : Cambio b x) (q : Vuelta n) (e : Identicos x n)
    (l : 2*n≤b) :
    x<raiz b (2*n) ∧ K b=raiz b (2*n) := by
  obtain ⟨p,t⟩ := actual h q e
  have m := en.mpr ⟨l,q⟩
  have g := lados m
  have a := (lados (en.mpr ⟨p,q⟩)).2
  rw [t] at a
  have v := a.trans (g.2.abre (Nat.le_succ b)).sim
  have r := compara h.2 g.1.1 v
  have d : x<raiz b (2*n) := r.lt_of_ne (fun f=>fuera m (f ▸ h.1.1))
  exact ⟨d,CodexBUnionReal.unico ⟨g.1,fun w=>w.2.2 _ h.2.1 d v.sim⟩⟩

theorem descenso (h : Cambio b x) (r : Cambio c y) (l : b<c) (e : Identicos x y) :
    y<x := by
  obtain ⟨n,q,f,t,g⟩ := cambio_ciclo h
  have w := identicos_trans (identicos_symm e) g
  have a := (relevo r q w (f.trans l)).1
  have p : 0<2*n := by have := (show n%3=1 from q.1);omega
  exact a.trans_le ((decrece p f l).trans t.le)

theorem primero (q : Vuelta n) : Cambio (2*n-1) (CodexBFinito.G n) := by
  have h := (CodexBFinito.asociado q.1).2
  have p : n%3=1 := q.1
  refine ⟨h,?_⟩
  by_contra v
  have f := (CodexBBalanceReal.cuando _).mp ⟨_,libre h.1,v⟩
  exact f.2 (by rw [show (2*n-1+1)/2=n by omega];exact q)

end CodexBCambiosCiclo

#print axioms CodexBCambiosCiclo.cambia
#print axioms CodexBCambiosCiclo.en_fuga
#print axioms CodexBCambiosCiclo.relevo
#print axioms CodexBCambiosCiclo.descenso
#print axioms CodexBCambiosCiclo.primero
