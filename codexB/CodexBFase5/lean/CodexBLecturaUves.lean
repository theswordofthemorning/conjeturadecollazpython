import CodexBUvesDisjuntas

/- Codex B · Dos tipos de V a altura finita. Una es la primera que
   abre la frontera. La otra señala un ciclo encerrado distinto del 1.
   El mismo origen puede probar ambos hechos en un corte pequeño. -/
namespace CodexBLecturaUves
open Salidas CodexBPrimerExceso CodexBMinimoFranja CodexBEntrada
open CodexBUvesDisjuntas CodexBVuelta CodexBIdentidad CodexBVertice
open IgualdadIdentitaria Finset
variable {x y k n N : ℕ}

def Afuera (k x : ℕ) := ∃ P<2*2^k, Uve (2^k) P ∧ Sale (2^k-1) x P
def Adentro (k x : ℕ) := ∃ n<2^k, 1<n ∧ 2*n<2^k ∧ Vuelta n ∧
  ∃ i<2^k, iterar i x=2*n

theorem afuera (p : 0<x) (l : x<2^k) : Afuera k x ↔ LlegaAlto k x := by
  constructor
  · rintro ⟨P,_,u,q⟩
    obtain ⟨i,e,_⟩ := hasta q
    exact ⟨p,i,by rw [e];exact u.1⟩
  intro h
  obtain ⟨z,_,a,o,t,i,e,q⟩ := primero h l
  have r : 2*T z=3*z+1 := by unfold T;split <;> omega
  refine ⟨T z,by omega,⟨t,by omega,by unfold EsV;omega⟩,?_⟩
  apply desde (i:=i) (fun j u=>by have := q j u;omega)
  rw [e]
  exact .dentro (by omega) (.fuera (by omega))

theorem corta (p : 0<x) (l : ∀ i, iterar i x<N) (v : hits y x) :
    ∃ i<N, iterar i x=y := by
  let i := Nat.find v
  have g : iterar i x=y := Nat.find_spec v
  have h : ∀ j< i, iterar j x≠y := fun j u=>Nat.find_min v u
  have t {a b : ℕ} (d : a<b) (f : b< i) (e : iterar a x=iterar b x) : False := by
    apply h (a+(i-b)) (by omega)
    rw [sumar,e,←sumar,Nat.add_sub_of_le f.le,g]
  have w := card_le_card_of_injOn (s:=range i) (t:=Icc 1 (N-1)) (fun j=>iterar j x)
    (fun j _=>mem_Icc.mpr ⟨BasesPadres.positivo _ _ p,by change iterar j x≤N-1;have := l j;omega⟩)
    (by
      intro a r b s e
      rcases lt_trichotomy a b with d|d|d
      · exact (t d (mem_range.mp s) e).elim
      · exact d
      exact (t d (mem_range.mp r) e.symm).elim)
  rw [card_range,Nat.card_Icc] at w
  exact ⟨i,by have := l 0;omega,g⟩

theorem otro (a : Adentro k x) : ¬LlegaA1 x := by
  rintro h
  obtain ⟨n,_,v,_,g,i,_,e⟩ := a
  have u := identicos_trans (QuinceMenos.adelante i x)
    (show Identicos (iterar i x) n by rw [e];exact identicos_symm (repite g).2)
  have q := identicos_trans (identicos_symm u) ((llega_a_1_iff _).mp h)
  have := unico_en_clase g unidad q
  omega

theorem ciclo (p : 0<x) (l : ∀ i, iterar i x<2^k) (h : ¬LlegaA1 x) :
    Adentro k x := by
  have r : Repite x := by
    by_contra q
    obtain ⟨_,j,v⟩ := CodexBEstableFranja.alto p q k
    exact (l j).not_ge v
  obtain ⟨i,w⟩ := r
  obtain ⟨n,u,e⟩ := la_mayor (BasesPadres.positivo _ _ p) w
  have g := identicos_trans (QuinceMenos.adelante i x) e
  obtain ⟨j,m,d⟩ := corta p l (CodexBEntrada.llega (repite u).1 g)
  have a := l j
  rw [d] at a
  have s : 1<n := by
    have b : n%3=1 := u.1
    by_contra! c
    have y := identicos_trans g (identicos_symm (repite u).2)
    rw [show n=1 by omega] at y
    exact h ((llega_a_1_iff _).mpr y)
  exact ⟨n,by omega,s,a,u,j,m,d⟩

theorem esV (u : Vuelta n) : EsV (2*(2*n)) := by
  have h : n%3=1 := u.1
  unfold EsV
  omega

end CodexBLecturaUves

#print axioms CodexBLecturaUves.afuera
#print axioms CodexBLecturaUves.corta
#print axioms CodexBLecturaUves.otro
#print axioms CodexBLecturaUves.ciclo
#print axioms CodexBLecturaUves.esV
