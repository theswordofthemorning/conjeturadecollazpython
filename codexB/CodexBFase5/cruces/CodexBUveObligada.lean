import CodexBPuntoObligado
import CodexBUnionDeV

/- Codex B · En el mapa clásico, la única V que casi toda su clase
   visita sin estar ella en un ciclo es el 16. El reloj sigue tras 1. -/
namespace CodexBUveObligada
open Salidas Reinicios CodexBIdentidad IgualdadIdentitaria CodexBUnionDeV
open CodexBEntrada CodexBClaseComun CodexBCasiEnClase CodexBVertice
open Filter Topology
variable {x y v : ℕ}

def Ciclo (v : ℕ) := ∃ i, camino (i+1) v=v

theorem mitad (y : ℕ) : IgualdadIdentitaria.paso (2*y)=y := by rw [paso_par (by omega)];omega

theorem entrada (x : ℕ) : Va x (2*T x) := by
  by_cases e : x%2=0
  · exact ⟨0,show x=2*T x by rw [T,ite_eq_left e];omega⟩
  exact ⟨1,show IgualdadIdentitaria.paso x=2*T x by rw [paso_impar (by omega),T,ite_eq_right e];omega⟩

theorem atajo (x y : ℕ) : Va x (2*y) ↔ ∃ i, iterar (i+1) x=y := by
  constructor
  · rintro ⟨k,e⟩
    rw [CodexBSaldoRelativo.avance] at e
    refine ⟨_,(CodexBEncuentroReloj.pasa x k).trans ?_⟩
    rw [e,T,ite_eq_left (by omega)]
    omega
  rintro ⟨i,e⟩
  rw [CodexBVisita.paso] at e
  rw [←e]
  exact sigue ⟨i+peso i x,CodexBUveReal.atajo _ _⟩ (entrada _)

theorem ciclo (y : ℕ) : Ciclo (2*y) ↔ Periodico y := by
  rw [←show Va y (2*y) ↔ Periodico y from atajo y y]
  have e (i : ℕ) : camino (i+1) (2*y)=camino i y := by
    rw [Nat.add_comm,camino_suma,show camino 1 (2*y)=y from mitad y]
  unfold Ciclo Va
  simp only [e]

theorem misma (y : ℕ) : Clase (2*y)=Clase y := by
  have e := identidad (show Va (2*y) y from ⟨1,mitad _⟩)
  exact funext fun _=>propext ⟨fun h=>identicos_trans h e,
    fun h=>identicos_trans h (identicos_symm e)⟩

theorem casi (y : ℕ) : Casi (2*y) (fun x=>Va x (2*y)) ↔ Casi y (hits y) := by
  have e : Casi (2*y) (fun x=>Va x (2*y)) ↔ Casi y (fun x=>Va x (2*y)) := by
    unfold Casi
    rw [misma]
  rw [e]
  refine ⟨fun h=>h.para (fun x _ v=>?_),fun h=>h.desde ?_⟩
  · obtain ⟨i,p⟩ := (atajo x y).mp v
    exact ⟨i+1,p⟩
  filter_upwards [eventually_gt_atTop y] with x p _
  rintro ⟨_|i,g⟩
  · exact (p.ne (show x=y from g).symm).elim
  exact (atajo x y).mpr ⟨i,g⟩

theorem todos (h : EsV v) : Casi v (fun x=>Va x v) ↔ Ciclo v ∨ v=16 := by
  unfold EsV at h
  have : ∃ y, v=2*y := ⟨v/2,by omega⟩
  obtain ⟨y,rfl⟩ := this
  rw [casi,ciclo,CodexBPuntoObligado.todos (by omega)]
  exact or_congr Iff.rfl (by omega)

theorem dieciseis : ¬Ciclo 16 ∧ Casi 16 (fun x=>Va x 16) := by
  have t : ¬Ciclo (2*8) := fun h=>CodexBPuntoObligado.fuera ((ciclo _).mp h)
  exact ⟨t,(todos (by unfold EsV;decide)).mpr (.inr rfl)⟩

theorem excepciones (x : ℕ) : Va x 16 ↔ Clase 16 x ∧ x∉[1,2,4,8] := by
  have t : Clase 16 x ↔ Clase 8 x := by rw [←misma 8]
  change Va x (2*8) ↔ _
  rw [atajo,t]
  constructor
  · rintro ⟨i,h⟩
    refine ⟨(shortcut _ _).mpr ⟨i+1,0,h⟩,?_⟩
    have a := CodexBEntrada.despues (z:=x) (d:=i+1)
    have out : ¬Periodico x := fun b=>CodexBPuntoObligado.fuera (h ▸ a b)
    have u : ¬Periodico 8 := CodexBPuntoObligado.fuera
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl)
    · exact out ⟨1,rfl⟩
    · exact out ⟨1,rfl⟩
    · exact u ⟨i+1,show iterar (i+1) (T 8)=8 from h⟩
    exact u ⟨i,h⟩
  rintro ⟨g,q⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at q
  by_cases l : 4<x
  · obtain ⟨_|i,r⟩ := CodexBPuntoObligado.pasa (.inr (.inr rfl)) l g
    · exact (q (.inr (.inr (.inr r)))).elim
    exact ⟨i,r⟩
  have u : 0<x := by
    by_contra! b
    have e : x=0 := by omega
    subst x
    obtain ⟨d,r⟩ := CodexBEntrada.llega CodexBCancelarTotal.uno
      (identicos_trans g ((shortcut 8 1).mpr ⟨3,0,rfl⟩))
    have e (k : ℕ) : iterar k 0=0 := by induction k <;> trivial
    exact (by omega : 0≠1) ((e d).symm.trans r)
  have : x=3 := by omega
  exact ⟨1,by rw [this];rfl⟩

end CodexBUveObligada
#print axioms CodexBUveObligada.atajo
#print axioms CodexBUveObligada.ciclo
#print axioms CodexBUveObligada.todos
#print axioms CodexBUveObligada.dieciseis
#print axioms CodexBUveObligada.excepciones
