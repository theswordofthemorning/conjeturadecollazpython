/- Gatas y Ratón. Control de una rama inversa que se separa de la
   trayectoria izquierda en la última entrada. -/
import UnaVisita
import VisitaCinco
namespace Franjas.Capas
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

-- t puede ser cualquier representante por debajo de x.
def Resto (d t x : Nat) := ∃ v, x=t+3^d*v
def Sin (s n x : Nat) := ∀ j<s, ∀ u, iterar j u=x → n≤u

def impar (d t : Nat) := if d=0 then 0 else (2*t-1)/3

def seguro : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,s,_,_,l,_ => 0<s || 500≤l
  | k+1,s,d,t,l,a =>
    (0<s || 500≤l) &&
    (a==0 || seguro k (s-1) d (2*t) (2*max 500 l) 2) &&
    (a==1 || (d != 0 && t%3!=2) ||
      seguro k (s-1) (d-1) (impar d t) ((2*max 500 l-1)/3) 2)

theorem baja {s n x y : Nat} (h : Sin s n x) (e : T y=x) : Sin (s-1) n y := by
  intro j hj u a
  apply h (j+1) (by omega) u
  rw [sumar j 1,iterar,iterar,a,e]

theorem restoImpar {d t x y : Nat} (r : Resto d t x) (e : 3*y+1=2*x) :
    (d=0 ∨ t%3=2) ∧ Resto (d-1) (impar d t) y := by
  obtain ⟨v,r⟩ := r
  cases d with
  | zero => exact ⟨Or.inl rfl, y, by simp [impar]⟩
  | succ d =>
    rw [Nat.pow_succ',Nat.mul_assoc] at r
    refine ⟨Or.inr (by omega),2*v,?_⟩
    simp only [Nat.succ_sub_one,impar,Nat.succ_ne_zero,if_false,Nat.mul_left_comm (3^d) 2]
    omega

theorem descarta {k s d t l a n x j u : Nat}
    (b : seguro k s d t l a) (hn : 500≤n) (f : Sin s n x)
    (r : Resto d t x) (c : l*n≤500*x) (hj : j≤k)
    (dif : ∀ v, j=v+1 → iterar v u%2≠a) (e : iterar j u=x) : n≤u := by
  induction k generalizing s d t l a x j with
  | zero =>
    simp only [seguro,Bool.or_eq_true,decide_eq_true_eq] at b
    rw [show j=0 by omega,iterar] at e
    rcases b with b|b
    · exact f 0 b u e
    have := Nat.mul_le_mul_right n b
    omega
  | succ k ih =>
    simp only [seguro,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      beq_iff_eq,bne_iff_ne] at b
    have nx : n≤x := by
      rcases b.1.1 with z|z
      · exact f 0 z x rfl
      have := Nat.mul_le_mul_right n z
      omega
    have w : max 500 l*n≤500*x := by
      rcases Nat.le_total 500 l with g|g
      · rw [Nat.max_eq_right g]; exact c
      rw [Nat.max_eq_left g]; omega
    cases j with
    | zero => rw [iterar] at e; omega
    | succ j =>
      rw [sumar j 1,iterar,iterar] at e
      have h := marcha (iterar j u)
      rw [e] at h
      have z := dif j rfl
      rcases h with ⟨par,h⟩|⟨par,h⟩
      · obtain ⟨v,r⟩ := r
        refine ih (b.1.2.resolve_left (by omega)) (baja f e) ⟨2*v,?_⟩ ?_ (j:=j)
          (by omega) (by intros; omega) rfl
        · rw [Nat.mul_left_comm]; omega
        rw [Nat.mul_assoc]; omega
      obtain ⟨v,r⟩ := restoImpar r h
      refine ih (b.2.resolve_left (by omega)) (baja f e) r ?_ (j:=j)
        (by omega) (by intros; omega) rfl
      have g := Nat.mul_le_mul_right n
        (Nat.div_mul_le_self (2*max 500 l-1) 3)
      have u1 := Nat.mul_le_mul_right n (show 1≤2*max 500 l by omega)
      have u2 : (2*max 500 l-1)*n+n=2*(max 500 l*n) := by
        rw [Nat.sub_mul,Nat.mul_assoc,Nat.one_mul]
        rw [Nat.mul_assoc,Nat.one_mul] at u1
        omega
      rw [Nat.mul_right_comm _ 3 n] at g
      omega

def Cruce (n x J : Nat) := ∀ j≤J, ∀ u, iterar j u=T x →
  (∀ v, j=v+1 → iterar v u%2≠x%2) → n≤u

theorem pasar {n x J : Nat} (c : Cruce n x J) (h : Sin J n x) :
    Sin (J+1) n (T x) := by
  intro j hj u e
  cases j with
  | zero => exact c 0 (by omega) u e (by intros; omega)
  | succ j =>
    by_cases p : iterar j u%2=x%2
    · rw [sumar j 1,iterar,iterar] at e
      have v := marcha (iterar j u)
      have w := marcha x
      rw [p,e] at v
      unfold Paso at v w
      exact h j (by omega) u (by omega)
    exact c _ (by omega) u e (by intro v he; rw [show v=j by omega]; exact p)

def examinar (i : Nat) := if i=0 ∨ i=3 then 6 else max 15 (i+1)

def inicia (i : Nat) :=
  let d := peso (i+1) 1989627
  seguro (examinar i) 0 d (iterar (i+1) 1989627) (500*3^d/2^(i+1)) (iterar i 1989627%2)

theorem arranque : (List.range 21).all inicia := by decide +kernel

theorem inicial {n i J : Nat} (r : n%2097152=1989627) (hi : i<21)
    (bJ : J≤examinar i) : Cruce n (iterar i n) J := by
  have e : n%2^21=1989627 := r
  have p := levantarHasta (n:=n) (i:=21) (j:=i+1) (by omega)
  have a := levantarHasta (n:=n) (i:=21) (j:=i) (by omega)
  dsimp only at p a
  rw [e] at p a
  have par : iterar i n%2=iterar i 1989627%2 := by
    have d := a.1
    rw [show 21-i=1+(20-i) by omega,Nat.pow_add,Nat.pow_one,
        Nat.mul_assoc 2,Nat.mul_left_comm _ 2] at d
    omega
  have b := List.all_eq_true.mp arranque i (List.mem_range.mpr hi)
  unfold inicia at b
  dsimp only at b
  rw [←par] at b
  rw [show iterar (i+1) n=T (iterar i n) from (ultimo i n).1] at p
  intro j hj u f g
  refine descarta b (by omega) (by intro l hl; omega) ⟨_,p.1⟩ ?_ (Nat.le_trans hj bJ) g f
  have l := pendiente n (i+1)
  rw [p.2] at l
  have c := Nat.mul_le_mul_right n (Nat.div_mul_le_self
    (500*3^peso (i+1) 1989627) (2^(i+1)))
  rw [Nat.mul_right_comm _ (2^(i+1)) n,Nat.mul_assoc 500] at c
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (i+1))
  rw [Nat.mul_assoc 500,Nat.mul_comm (T (iterar i n)),←(ultimo i n).1]
  omega

theorem primeras {n i : Nat} (r : n%2097152=1989627) (hi : i≤21) :
    Sin (i+1) n (iterar i n) := by
  induction i with
  | zero =>
    intro j hj u e
    rw [show j=0 by omega,iterar,iterar] at e
    omega
  | succ i ih =>
    rw [(ultimo i n).1]
    exact pasar (inicial r (by omega) (by unfold examinar; split <;> omega)) (ih (by omega))

#print axioms descarta
#print axioms primeras
end Franjas.Capas
