/- Una marca exterior con entrada tardía requiere un testigo
   inverso de longitud fija. Los testigos sirven para todos los techos. -/
import LimiteCadenas
namespace CorteInverso
open Salidas PrimeraMarca EsperaMarcas PalabrasExcursion
open TiempoTecho SumaParidades SumaBinomial
variable {M x n h i k L b : Nat}

def Fondo (h n : Nat) :=
  ∃ u, u≤5*(24*n+17) ∧ T (T (iterar h u))=27*n+20

def Rastro (M h n : Nat) :=
  ∃ u, Fecha M u n h ∧ ∀ j, j≤h → iterar j u≤5*(24*n+17)

theorem fondo (p : Rastro M h n) : Fondo h n := by
  obtain ⟨u,z,v⟩ := p
  exact ⟨u,v 0 (Nat.zero_le _),z.1.2⟩

theorem rastro (a : x≤M) (p : Fecha M x n i) (g : h≤i) : Rastro M h n := by
  have v := p.1.1
  have q : Fecha (24*n+16) x n i :=
    ⟨⟨by omega,p.1.2⟩,fun j d k t => p.2 j d k ⟨by have := t.1; omega,t.2⟩⟩
  refine ⟨iterar (i-h) x,⟨?_,?_⟩,?_⟩
  · rw [← sumar,show i-h+h=i by omega]; exact p.1
  · intro j t
    rw [← sumar]
    exact p.2 _ (by omega)
  intro j t
  rw [← sumar]
  have := BosqueEventos.acotar (by omega : x≤24*n+17) q (by omega : i-h+j≤i)
  omega

theorem corta (a : x≤M) (s : ¬Rastro M h n) :
    Primera M x n ↔ ∃ j, j<h ∧ Fecha M x n j := by
  constructor
  · rintro ⟨j,v⟩
    exact ⟨j,Nat.lt_of_not_le fun t => s (rastro a (i:=j) v t),v⟩
  rintro ⟨j,_,v⟩
  exact ⟨j,v⟩

def colaAlta (h r : Nat) : Nat := if 2^h<10*3^r then 1 else 0

def cargo (h x : Nat) : Nat := if x<2^h then 1 else colaAlta h (cuenta h x)

theorem peso (v : x≤5*(24*n+17)) (g : T (T (iterar h x))=27*n+20) :
    1≤cargo h x := by
  have y := (formas.mp (show Evento 0 (iterar h x) n from ⟨by omega,g⟩)).2
  unfold cargo
  split
  · exact Nat.le_refl _
  next u =>
    have t : 2^h<10*3^(cuenta h x) := by
      apply Nat.lt_of_not_le
      intro z
      have w := Nat.mul_le_mul_right (iterar h x) z
      have e := Nat.mul_le_mul_left (3^(cuenta h x)) (by omega : x+2^h≤10*iterar h x)
      rw [Nat.mul_left_comm,← Nat.mul_assoc] at e
      have := RetornoExcursion.final h x
      omega
    simp [colaAlta,t]

theorem bloques (h b : Nat) :
    suma (cargo h) ((b+1)*2^h)=2^h+b*total h (colaAlta h) := by
  induction b with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
    have v := constante 1 (2^h)
    rw [Nat.mul_one] at v
    refine Eq.trans ?_ v
    exact Nat.le_antisymm (comparar fun i u => by simp [cargo,u])
      (comparar fun i u => by simp [cargo,u])
  | succ b ih =>
    rw [Nat.succ_mul (b+1),CapasPrefijos.partir,ih]
    have a := periodo h (colaAlta h) (q:=1) (by decide) ((b+1)*2^h)
    simp only [Nat.one_mul] at a
    have e (i : Nat) : cargo h ((b+1)*2^h+i)=colaAlta h (cuenta h ((b+1)*2^h+i)) := by
      rw [cargo,if_neg (by rw [Nat.succ_mul]; omega)]
    simp only [e]
    rw [a,Nat.succ_mul b (total h _),Nat.add_assoc]

theorem cantidad {A : Nat → Nat} (v : 5*L<(b+1)*2^h)
    (g : ∀ i, i<k → 24*A i+17≤L ∧ Fondo h (A i))
    (d : ∀ i j, i<j → j<k → A i≠A j) :
    k≤2^h+b*total h (colaAlta h) := by
  have e (i : Nat) : ∃ u, i<k →
      u≤5*(24*A i+17) ∧ T (T (iterar h u))=27*A i+20 := by
    by_cases z : i<k
    · obtain ⟨u,w⟩ := (g i z).2
      exact ⟨u,fun _ => w⟩
    exact ⟨0,fun t => False.elim (z t)⟩
  let f := fun i => Classical.choose (e i)
  have t (i : Nat) (p : i<k) : f i≤5*(24*A i+17) ∧
      T (T (iterar h (f i)))=27*A i+20 := Classical.choose_spec (e i) p
  have a (i : Nat) (p : i<k) : f i<(b+1)*2^h := by
    have := (g i p).1
    have := (t i p).1
    omega
  have w (i j : Nat) (q : i<j) (r : j<k) : f i≠f j := by
    intro y
    have u := (t i (by omega)).2
    rw [y,(t j r).2] at u
    exact d i j q r (by omega)
  have u := inferior (fun i => cargo h (f i)) 1 (l:=k)
    (fun i p => peso (t i p).1 (t i p).2)
  rw [Nat.mul_one] at u
  rw [← bloques]
  exact Nat.le_trans u (inyectiva (cargo h) a w)

end CorteInverso
#print axioms CorteInverso.fondo
#print axioms CorteInverso.rastro
#print axioms CorteInverso.corta
#print axioms CorteInverso.peso
#print axioms CorteInverso.bloques
#print axioms CorteInverso.cantidad
