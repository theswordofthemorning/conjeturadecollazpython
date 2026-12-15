/- Palabras que empiezan con impar y dejan por lo menos tres
   impares entre dos pares consecutivos. Índices de entrada desde 16. -/
import BaseVariable
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3100000
attribute [local irreducible] iterar peso T

def Separados (n H : Nat) : Prop :=
  ∀ i, 16≤i → i<H → iterar i n%2=0 →
    16<i ∧ ∀ j, 16≤j → j<i → iterar j n%2=0 → j+4≤i

def MargenPar (n H r : Nat) : Prop :=
  ∀ i, 16≤i → i<H → iterar i n%2=0 → i+3≤H+r

inductive Espaciada (n : Nat) : Nat → Nat → Prop where
  | base (r) : Espaciada n 16 r
  | impar {h r} (p : Espaciada n h (r+1)) (u : iterar h n%2=1) :
      Espaciada n (h+1) r
  | par {h r} (p : Espaciada n h 0) (u : iterar h n%2=1)
      (v : iterar (h+1) n%2=0) (a : 2≤r) : Espaciada n (h+2) r

theorem recortaPares {n H h : Nat} (a : Separados n H) (l : h≤H) : Separados n h :=
  fun i g b => a i g (by omega)

theorem antesDelPar {n H h : Nat} (a : Separados n H) (b : 16≤h) (l : h+1<H)
    (u : iterar (h+1) n%2=0) : iterar h n%2=1 := by
  have t := (a (h+1) (by omega) l u).2 h b (by omega)
  rcases Nat.mod_two_eq_zero_or_one (iterar h n) with x|x
  · have := t x; omega
  · exact x

theorem leeSeparados {n H r : Nat} (a : Separados n H) (g : 16≤H)
    (b : MargenPar n H r) : Espaciada n H r := by
  induction H using Nat.strongRecOn generalizing r with
  | ind H ih =>
    by_cases l : H=16
    · subst H; exact .base _
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show H≠0 by omega)
    rcases Nat.mod_two_eq_zero_or_one (iterar h n) with u|u
    · have f := a h (by omega) (by omega) u
      have y := b h (by omega) (by omega) u
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
      apply Espaciada.par _ (antesDelPar a (by omega) (by omega) u) u (by omega)
      apply ih j (by omega) (recortaPares a (by omega)) (by omega)
      intro i d l v
      have := f.2 i d (by omega) v
      omega
    · apply Espaciada.impar _ u
      apply ih h (by omega) (recortaPares a (by omega)) (by omega)
      intro i d l v
      have := b i d (by omega) v
      omega

theorem creceEspaciada {n H r : Nat} (p : 11≤peso 16 n) (l : Espaciada n H r) :
    2^H<3^peso H n ∧ (r=0 → 4*2^H<3*3^peso H n) := by
  induction l with
  | base r =>
    have := Nat.pow_le_pow_right (by decide : 0<3) p
    constructor <;> omega
  | @impar h r v u ih =>
    rw [(ultimo h _).2,u,Nat.pow_succ,Nat.pow_succ 3]
    constructor <;> omega
  | @par h r v u a b ih =>
    rw [(ultimo (h+1) _).2,a,Nat.add_zero,(ultimo h _).2,u,Nat.pow_add 2 h 2,Nat.pow_succ 3]
    have := ih.2 rfl
    constructor <;> omega

theorem sinAlineada {n H r j m k D : Nat} (p : 11≤peso 16 n) (b : SinDos n 16)
    (m0 : 0<m) (mn : m<n) (l : Espaciada n H r)
    (v : Alineada n H m j r k D) (f : H=16 → 4*D<5*2^k) : False := by
  induction l generalizing j k D with
  | base r => exact descartaBase v p (f rfl) b m0 mn
  | impar a u ih =>
    obtain ⟨i,g,F,w,z⟩ := pasoImparRelojes v (creceEspaciada p (.impar a u)).1 u
    exact ih w (fun _ => z)
  | par a u c e ih =>
    obtain ⟨i,g,F,w,z⟩ := pasoParRelojes v (creceEspaciada p (.par a u c e)).1 u c e
    exact ih w (fun _ => z)

theorem sinDerechoVariable {n H a : Nat} (p : 11≤peso 16 n) (b : SinDos n 16)
    (l : Separados n H) (u : 16<H) (e : a=1 ∨ a=2) :
    ¬Listo n H (peso H n+2+1) (3*iterar H n+a) := by
  have f : Espaciada n H 2 := leeSeparados l (by omega) (by intro i x z v; omega)
  rintro ⟨m,j,m0,mn,v⟩
  obtain ⟨i,k,D,w⟩ := iniciaRelojes (creceEspaciada p f).1 v e
  exact sinAlineada p b m0 mn f w (by omega)

#print axioms leeSeparados
#print axioms creceEspaciada
#print axioms sinAlineada
#print axioms sinDerechoVariable
end RamaImpar
