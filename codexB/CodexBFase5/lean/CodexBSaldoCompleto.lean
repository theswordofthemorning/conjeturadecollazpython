import CodexBListaCompleta
import CodexBSaldo

/- Codex B · El exceso sobre el número fijo de salidas es exactamente
   el número de ciclos positivos distintos que ya caben en el techo. -/
namespace CodexBSaldoCompleto
open Salidas CodexBPrimerExceso CodexBComponente CodexBListaCompleta
open CodexBIdentidad CodexBVuelta CodexBEntrada IgualdadIdentitaria Finset
variable {b x n m : ℕ}

def cumbres (b : ℕ) :=
  (range (b+1)).filter (fun n=>2*n≤b ∧ Vuelta n)

theorem en : n∈cumbres b ↔ 2*n≤b ∧ Vuelta n := by
  simp only [cumbres,mem_filter,mem_range]
  exact ⟨And.right,fun h=>⟨by have := h.1;omega,h⟩⟩

theorem lados (a : n∈cumbres b) : Libre b (raiz b (2*n)) ∧ Une b (raiz b (2*n)) (2*n) := by
  obtain ⟨l,g⟩ := en.mp a
  have := (show n%3=1 from g.1)
  exact datos (by omega) l

theorem distinta (h : m∈cumbres b) (a : n∈cumbres b)
    (e : raiz b (2*m)=raiz b (2*n)) : m=n := by
  have v := (lados h).2
  rw [e] at v
  have j := en.mp h
  have k := en.mp a
  exact unico_en_clase j.2 k.2 (identicos_trans (repite j.2).2
    (identicos_trans (v.sim.trans (lados a).2).clase (identicos_symm (repite k.2).2)))

theorem fuera (a : n∈cumbres b) : ¬Activo b (raiz b (2*n)) := by
  rintro ⟨s,_,_,e,_⟩
  have f := CodexBComponenteAbierta.salida (lados a).2 e
  obtain ⟨i,v,_⟩ := hasta f
  obtain ⟨l,w⟩ := en.mp a
  exact (mayor f).not_ge (v ▸ (cumbre w i).trans l)

theorem atrapada (h : Libre b x) (g : ¬Activo b x) :
    ∃ n∈cumbres b, raiz b (2*n)=x := by
  have q : ∀ i, iterar i x≤b := acota (fun s v=>g ⟨s,CodexBComponenteAbierta.lider h v⟩)
  have r : Repite x := by
    by_contra a
    obtain ⟨y,l⟩ := CodexBPermanencia.lejos (fuga.mp a) b
    exact g ⟨y,CodexBComponenteAbierta.lider h l⟩
  obtain ⟨i,v⟩ := r
  obtain ⟨n,w,e⟩ := la_mayor (BasesPadres.positivo _ _ h.1) v
  have a := identicos_trans (QuinceMenos.adelante i x) e
  obtain ⟨j,f⟩ := llega (repite w).1 a
  have u : Ruta b x (2*n) := ⟨j,f,fun k _=>q k⟩
  have t := en.mpr (show 2*n≤b ∧ Vuelta n from ⟨u.lados.2,w⟩)
  exact ⟨n,t,CodexBListaCompleta.unico (lados t).1 h ((lados t).2.trans u.une.sim)⟩

def selladas (b : ℕ) := (cumbres b).image (fun n=>raiz b (2*n))

theorem clasifica (b : ℕ) : lista b=CodexBSaldo.lista b ∪ selladas b := by
  ext x
  rw [mem,mem_union,CodexBSaldo.mem,selladas,mem_image]
  constructor
  · exact fun h=>or_iff_not_imp_left.mpr (atrapada h)
  rintro (p|⟨n,g,rfl⟩)
  · exact CodexBComponenteAbierta.libre p
  exact (lados g).1

theorem cuenta (b : ℕ) : (lista b).card=(CodexBSaldo.lista b).card+(cumbres b).card := by
  have d : Disjoint (CodexBSaldo.lista b) (selladas b) := by
    rw [Finset.disjoint_left]
    intro x r s
    obtain ⟨n,t,rfl⟩ := mem_image.mp s
    exact fuera t (CodexBSaldo.mem.mp r)
  rw [clasifica,card_union_of_disjoint d,selladas,card_image_of_injOn
    (fun _ p _ q e=>distinta p q e)]

theorem seis (k : ℕ) : (lista (6*k)).card=k+(cumbres (6*k)).card := by
  rw [cuenta,CodexBSaldo.seis]

end CodexBSaldoCompleto

#print axioms CodexBSaldoCompleto.atrapada
#print axioms CodexBSaldoCompleto.clasifica
#print axioms CodexBSaldoCompleto.cuenta
#print axioms CodexBSaldoCompleto.seis
