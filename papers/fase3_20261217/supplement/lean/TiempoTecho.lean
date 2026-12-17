/- Cota del tiempo de la primera visita. Las etiquetas se asignan
   al mínimo de la componente aun si se parte de otro vértice. -/
import EtiquetasTecho
import RetornoExcursion
import VentanasVisita
namespace TiempoTecho
open Salidas FuenteTerminal TechoTerminal MinimosTecho TramoTecho EtiquetasTecho
open PalabrasExcursion

def Antes (x z h : Nat) := ∀ i, i<h → iterar i x≠z
def Reserva (M m c : Nat) :=
  ∃ s y, Cerrada M s ∧ Red M s m ∧ Minimo M m ∧ Usa M s y c

variable {M m b i j k h n s t x y z c : Nat}

theorem unica (p : Reserva M m c) (q : Reserva M b c) : m=b := by
  obtain ⟨s,_,f,r,a,u⟩ := p
  obtain ⟨t,_,g,w,d,v⟩ := q
  rw [← (separa f g u v).1] at w
  have e := Red.unir (.vuelta r) w
  exact Nat.le_antisymm (a.2.2 _ e) (d.2.2 _ (.vuelta e))

theorem sinVuelta (p : iterar k x=z) (q : Antes x z h) (g : i<j) (a : j<h)
    (v : iterar i x=iterar j x) : False := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have b : h≤k := Nat.le_of_not_lt (fun e => q k e p)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : j≤k)
    rw [sumar,← v,← sumar] at p
    exact ih (i+l) (by omega) p

theorem ocupa (d : Minimo M m) (r : Red M s m) (f : Fuente n s) (a : M<24*n+17)
    (b : Red M s x) (g : Antes x (27*n+20) h) :
    Muchos h (Reserva M m) := by
  obtain ⟨k,p,q⟩ := TramoTecho.visita f a b
  have w : h≤k := Nat.le_of_not_lt (fun e => g k e p)
  have l (i : Nat) : ∃ c, i<h → Usa M s (iterar i x) c := by
    by_cases z : i<h
    · obtain ⟨c,t⟩ := asigna (q i (by omega))
      exact ⟨c,fun _ => t⟩
    exact ⟨0,fun e => False.elim (z e)⟩
  have u (i : Nat) := Classical.choose_spec (l i)
  refine ⟨fun i => Classical.choose (l i),fun i e => ⟨s,_,⟨n,f,a⟩,r,d,u i e⟩,?_⟩
  intro i j e v y
  have t := u i e
  dsimp only at y
  rw [y] at t
  have eq := (separa ⟨n,f,a⟩ ⟨n,f,a⟩ t (u j v)).2
  rcases Nat.lt_trichotomy i j with o|o|o
  · exact False.elim (sinVuelta p g o v eq)
  · exact o
  exact False.elim (sinVuelta p g o e eq.symm)

def suma (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => suma d k+d k

theorem reunir (m d : Nat → Nat) (k : Nat)
    (g : ∀ i j, i<j → j<k → m i≠m j)
    (p : ∀ i, i<k → Muchos (d i) (Reserva M (m i))) :
    Muchos (suma d k) (fun c => ∃ i, i<k ∧ Reserva M (m i) c) := by
  induction k with
  | zero => exact ninguno _
  | succ k ih =>
    have u := ih (fun i j a b => g i j a (by omega)) (fun i a => p i (by omega))
    have y := PalabrasExcursion.unir u (p k (by omega)) (by
      rintro c ⟨i,a,t⟩ e
      exact g i k a (by omega) (unica t e))
    refine imagen (f:=id) y ?_ (fun _ _ _ _ e => e)
    rintro c (⟨i,a,v⟩|v)
    · exact ⟨i,by omega,v⟩
    exact ⟨k,by omega,v⟩

theorem presupuesto (m d : Nat → Nat) (k : Nat)
    (g : ∀ i j, i<j → j<k → m i≠m j)
    (p : ∀ i, i<k → Muchos (d i) (Reserva M (m i))) :
    suma d k≤3*M+2 := by
  obtain ⟨f,u,a⟩ := reunir m d k g p
  apply Franjas.palomar f
  · intro i v
    obtain ⟨_,_,_,_,_,_,_,b⟩ := u i v
    exact tope b
  intro i j q b r
  have := a i j (by omega) b r
  omega

theorem pocos (p : Muchos k (fun m => Muchos h (Reserva M m))) : k*h≤3*M+2 := by
  obtain ⟨m,u,a⟩ := p
  have y := presupuesto m (fun _ => h) k (by
    intro i j l v e
    have := a i j (by omega) v e
    omega) u
  have e (n : Nat) : suma (fun _ => h) n=n*h := by
    induction n with
    | zero => simp [suma]
    | succ n ih => rw [suma,ih,Nat.succ_mul]
  rwa [e] at y

end TiempoTecho
#print axioms TiempoTecho.sinVuelta
#print axioms TiempoTecho.ocupa
#print axioms TiempoTecho.presupuesto
#print axioms TiempoTecho.pocos
