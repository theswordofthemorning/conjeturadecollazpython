/- Cruce de mínimos. A y B representan la pendiente A/(escala*B).
   El enlace de las ventanas con trayectorias se comprueba por separado. -/
import Init
namespace Franjas.Costes
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

structure Ventana where
  d : Nat
  l : Nat
  h : Nat

def escala : Nat := 2^90*3^60

def tramo (d a b c e : Nat) : Ventana :=
  ⟨d, escala*a/b, escala*c/e⟩

def uno (d a : Nat) : Ventana :=
  let x := escala*2^(d-4)/3^a
  ⟨d, x, min (17*x/16) (3*escala/2)⟩

def primeras : List Ventana :=
  [uno 4 0, uno 22 11, uno 25 13, uno 28 15, uno 31 17, uno 33 18,
   uno 36 20, uno 39 22, uno 41 23, uno 44 25, uno 47 27]

def juntas : List Ventana :=
  [tramo 41 262144 177147 3 2,
   tramo 52 729 512 299067162755072 205891132094649,
   tramo 60 72057594037927936 50031545098999707 3 2,
   tramo 61 1 1 4131 4096,
   tramo 71 1024 729 156797324626531188736 109418989131512359209,
   tramo 74 2251799813685248 1853020188851841 17825792 14348907,
   tramo 74 8192 6561 1254378597012249509888 984770902183611232881,
   tramo 77 65536 59049 10035028776097996079104 8862938119652501095929,
   tramo 82 302231454903657293676544 239299329230617529590083 334611 262144,
   tramo 85 2417851639229258349412352 2153693963075557766310747 37179 32768,
   tramo 93 19683 16384 43211719081593 35184372088832,
   tramo 93 4294967296 3486784401 657655645870358271040159744 523347633027360537213511521]

def parejas : List (Nat × Nat) :=
  [(4,61),(22,41),(28,74),(28,93),(33,52),(33,60),(33,71),
   (36,74),(36,82),(36,93),(39,77),(39,85),(41,60)]

def cubre (l h d : Nat) (v : Ventana) : Bool :=
  v.d<d && v.l≤l && h≤v.h

def admite (u v : Ventana) : Bool :=
  let l := max u.l v.l
  let h := min u.h v.h
  parejas.contains (u.d,v.d) || h≤l ||
    primeras.any (cubre l h u.d) || juntas.any (cubre l h v.d)

theorem certificado : primeras.all fun u => juntas.all (admite u) := by decide +kernel

def Minimo (xs : List Ventana) (A B d : Nat) :=
  (∃ u∈xs, d=u.d ∧ u.l*B<A ∧ A<u.h*B) ∧
  ∀ u∈xs, u.l*B<A → A<u.h*B → d≤u.d

theorem descarta {xs : List Ventana} {A B d l h : Nat}
    (m : Minimo xs A B d) (a : l*B<A) (b : A<h*B)
    (t : xs.any (cubre l h d)) : False := by
  simp only [List.any_eq_true,cubre,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨u,p,⟨⟨e,f⟩,g⟩⟩ := t
  exact Nat.not_le_of_gt e (m.2 u p (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right B f) a)
    (Nat.lt_of_lt_of_le b (Nat.mul_le_mul_right B g)))

theorem costes {A B d e : Nat} (p : Minimo primeras A B d) (q : Minimo juntas A B e) :
    (d,e)∈parejas ∧ e-d∈[19,27,38,46,57,65] := by
  obtain ⟨u,hu,rfl,ul,uh⟩ := p.1
  obtain ⟨v,hv,rfl,vl,vh⟩ := q.1
  have a : max u.l v.l*B<A := by
    by_cases r : u.l≤v.l
    · rw [Nat.max_eq_right r]; exact vl
    rw [Nat.max_eq_left (by omega : v.l≤u.l)]; exact ul
  have b : A<min u.h v.h*B := by
    by_cases r : u.h≤v.h
    · rw [Nat.min_eq_left r]; exact uh
    rw [Nat.min_eq_right (by omega : v.h≤u.h)]; exact vh
  have t := List.all_eq_true.mp (List.all_eq_true.mp certificado u hu) v hv
  simp only [admite,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at t
  rcases t with ((t|t)|t)|t
  · refine ⟨t,?_⟩
    simp [parejas] at t
    simp
    omega
  · have := Nat.mul_le_mul_right B t
    omega
  · exact (descarta p a b t).elim
  exact (descarta q a b t).elim

#print axioms certificado
#print axioms costes
end Franjas.Costes
