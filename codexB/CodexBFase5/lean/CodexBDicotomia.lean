import CodexBPeriodoPrecio

/- Codex B · En torno a un centro fijo, el periodo acaba siendo
   constante o tiende a infinito en todas las copias a la vez.
   En la segunda rama hay vueltas finitas en cualquier clase. -/
namespace CodexBDicotomia
open Filter Salidas CodexBEntorno CodexBEntrada CodexBFila CodexBRecorrido
open CodexBLimiteL CodexBPredecesores CodexBPeriodoPrecio CodexBLeyVuelta
open CodexBPermanentePrecio CodexBProgresionesL IgualdadIdentitaria
variable {x j : ℕ}

def Largo (x N : ℕ) := ∀ i, 0 < i → i≤N → L^[i] x≠x
def Diverge (x : ℕ) := ∀ N, ∀ᶠ d in cerca, Largo (x+d) N

theorem largo (p : Admite x) : Diverge x ↔ ¬Regresa x := by
  constructor
  · intro h r
    obtain ⟨j,g⟩ := CodexBPeriodoPrecio.existe r
    obtain ⟨_,t,w⟩ := ((h j).and (regreso p g.2.1)).exists
    exact t j g.1 le_rfl w
  intro h N
  refine (finitos (N+1) (fun i _=>todos p i)).mono ?_
  intro d t i u v e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  exact h ⟨k,(t _ (by omega)).mp e⟩

theorem alternativa (p : Admite x) :
    (∃ j, Exacto x j ∧ ∀ᶠ d in cerca, Periodo (x+d) j) ∨ Diverge x := by
  by_cases h : Regresa x
  · obtain ⟨j,g⟩ := CodexBPeriodoPrecio.existe h
    exact .inl ⟨j,g,transfiere p g⟩
  exact .inr ((largo p).mpr h)

theorem de_centro (p : Admite x) :
    Diverge x ↔ ∃! m, Permanente m ∧ ∃ i, limite^[i] m=x := by
  rw [largo p,CodexBRayoPrecio.rayo p]

theorem por_clase (p : Admite x) (v : Diverge x) (N : ℕ) :
    ∃ k, ∀ J K, k≤J → k≤K →
      (∀ t, 0<t → Largo (x+2^J*3^K*t) N) ∧
      ∀ u, 0<u → ∀ M, ∃ t j, M<t ∧ N<j ∧ Identicos u (x+2^J*3^K*t) ∧
        Periodo (x+2^J*3^K*t) j := by
  obtain ⟨k,r⟩ := todas (v N)
  refine ⟨k+1,?_⟩
  intro J K l h
  have f := r J K
  have g : ∀ t, 0<t → Largo (x+2^J*3^K*t) N := fun t=>f t (by omega) (by omega)
  refine ⟨g,?_⟩
  intro u d M
  obtain ⟨t,b,s,w⟩ := cualquier_clase p (J:=J) (K:=K) (by omega) (by omega) d M
  obtain ⟨j,e⟩ := CodexBPeriodoLocal.entero w
  exact ⟨t,j,b,lt_of_not_ge (fun q=>g t (by omega) j e.1 q e.2.1),s,e⟩

theorem fuga : (∃ x, 0<x ∧ ¬Repite x) ↔ ∃ x, Admite x ∧ Diverge x := by
  constructor
  · rintro ⟨x,p,h⟩
    obtain ⟨y,_,g⟩ := CodexBCentroFuga.minimo p h
    exact ⟨y,admite g,(largo (admite g)).mpr (CodexBRayoPrecio.primero g)⟩
  rintro ⟨x,p,r⟩
  exact ⟨x,by have := p.1;omega,fun w=>(largo p).mp r (si_ciclo p w)⟩

theorem todas_vuelven :
    (∀ x, 0<x → Repite x) ↔ ∀ x, Admite x → ∃ j, ∀ᶠ d in cerca, Periodo (x+d) j := by
  constructor
  · intro h x p
    obtain ⟨_,j,_,w⟩ := CodexBPeriodoLocal.exacto_local p (h x (by have := p.1;omega))
    exact ⟨j,w.mono (fun _ u=>u.1)⟩
  intro h x p
  by_contra u
  obtain ⟨y,r,f⟩ := fuga.mp ⟨x,p,u⟩
  obtain ⟨j,g⟩ := h _ r
  obtain ⟨_,t,w⟩ := ((f j).and g).exists
  exact t j w.1 le_rfl w.2.1

end CodexBDicotomia

#print axioms CodexBDicotomia.alternativa
#print axioms CodexBDicotomia.de_centro
#print axioms CodexBDicotomia.por_clase
#print axioms CodexBDicotomia.fuga
#print axioms CodexBDicotomia.todas_vuelven
