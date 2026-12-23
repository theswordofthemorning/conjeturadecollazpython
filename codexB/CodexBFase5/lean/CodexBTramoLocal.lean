import CodexBCoincidenciaLocal

/- Codex B · Un solo origen transporta un tramo completo de la regla
   de centros a una vuelta de la clase que se elija. -/
namespace CodexBTramoLocal
open Filter CodexBEntorno CodexBCima CodexBRecorrido CodexBFila CodexBEntrada
open CodexBFlechaAfin CodexBLimiteL CodexBPredecesores CodexBPeriodoPrecio
open CodexBCoincidenciaLocal CodexBDicotomia CodexBLeyVuelta CodexBProgresionesL
open IgualdadIdentitaria
variable {x y N R S M : ℕ}

def Lee (x X N R S M : ℕ) :=
  ∀ i≤N, let Z := L^[i] X
         let z := limite^[i] x
         M<Z ∧ Z=limite^[i] X ∧ Z≡z [MOD 2^R*3^S] ∧
           cima Z≡cima z [MOD 2^R*3^S]

theorem copia (x N R S M : ℕ) : ∀ᶠ d in cerca, Lee x (x+d) N R S M := by
  have l (i : ℕ) := aproxima (iterada x i) R S M
  have k (i : ℕ) := aproxima ((iterada x i).comp (CodexBCimaAfin.cima_afin _)) R S M
  refine ((dos_reglas x N).and (finitos (N+1) (fun i _=>(l i).and (k i)))).mono ?_
  rintro d ⟨g,h⟩ i v
  obtain ⟨⟨u,q⟩,_,r⟩ := h i (by omega)
  exact ⟨u,g i v,q,r⟩

theorem cualquiera (p : Admite x) (N R S M : ℕ) :
    ∃ k, ∀ J K, k≤J → k≤K → ∀ u, 0<u → ∀ B, ∃ t j, B<t ∧
      let X := x+2^J*3^K*t
      Admite X ∧ Identicos u X ∧ Lee x X N R S M ∧ Periodo X j ∧
      (j≤N → Exacto x j) := by
  obtain ⟨k,l⟩ := CodexBEntorno.todas
    ((CodexBEntornoZona.adm p).and ((copia x N R S M).and
      (finitos (N+1) (fun i _=>todos p i))))
  refine ⟨k+1,?_⟩
  intro J K a b u g B
  obtain ⟨t,c,f,e⟩ := cualquier_clase p (J:=J) (K:=K) (by omega) (by omega) g B
  obtain ⟨j,w⟩ := CodexBPeriodoLocal.entero e
  obtain ⟨m,s,r⟩ := l J K t (by omega) (by omega) (by omega)
  exact ⟨t,j,c,m,f,s,w,fun v=>⟨w.1,(r j (by omega)).mp w.2.1,
    fun i h o q=>w.2.2 i h o ((r i (by omega)).mpr q)⟩⟩

theorem largo (p : Admite x) (h : Diverge x) (N R S M : ℕ) :
    ∃ k, ∀ J K, k≤J → k≤K → ∀ u, 0<u → ∀ B, ∃ t j, B<t ∧ N<j ∧
      let X := x+2^J*3^K*t
      Admite X ∧ Identicos u X ∧ Lee x X N R S M ∧ Periodo X j := by
  obtain ⟨k,l⟩ := cualquiera p N R S M
  refine ⟨k,?_⟩
  intro J K a b u g B
  obtain ⟨t,j,c,m,f,s,w,e⟩ := l J K a b u g B
  refine ⟨t,j,c,?_,m,f,s,w⟩
  by_contra! r
  have no := (CodexBDicotomia.largo p).mp h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero w.1.ne'
  exact no ⟨i,(e r).2.1⟩

end CodexBTramoLocal

#print axioms CodexBTramoLocal.copia
#print axioms CodexBTramoLocal.cualquiera
#print axioms CodexBTramoLocal.largo
