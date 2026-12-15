/- Gatas y Ratón. Una visita exactamente en k, antes de la de uno.
   Se distinguen la visita puntual y la pregunta acumulada Visita. -/
import VentanaFisica
namespace Franjas.Intermedias
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Una
set_option maxHeartbeats 1200000

def Puntual (n k : Nat) :=
  ∃ j≤min k 4, ∃ u, 0<u ∧ u<n ∧ iterar j u=iterar k n

def BandaCuatro (k p : Nat) :=
  3*2^k<2*3^p ∧ 16*3^p<27*2^k

def Previo (n w : Nat) :=
  w%81≠79 ∧ (w%81=67 → 500*w≤898*n)

theorem filasPrevias : Una.filas.all (fun r =>
    r.t != 79 && (r.t != 67 || r.r.2 ≤ 898)) := by decide +kernel

theorem antes {n H k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (_hk : k<H) (a : 21≤k) (no : ¬Visita n (k+1) 1) : Previo n (iterar k n) := by
  obtain ⟨j,m,b,_,jh,g,_,m0,u,_,v,_,f⟩ := prefijoUno hn l
  have kj : k<j := by
    apply Nat.lt_of_not_ge
    intro r
    apply no
    have fw := f (n/2^j)
    rw [Nat.mod_add_div] at fw
    have z := Nat.mul_le_mul_right (n/2^j) (by omega : b≤2^j)
    have eq := Nat.mod_add_div n (2^j)
    exact ⟨j,by omega,1,by have := g.1; omega,_,by omega,by omega,fw⟩
  obtain ⟨⟨w,hw,_,e,_,s⟩,_⟩ := g.2.2.2 k a kj
  have d := List.all_eq_true.mp filasPrevias w hw
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at d
  refine ⟨by omega,?_⟩
  intro h
  exact Nat.le_trans s (Nat.mul_le_mul_right n (by omega))

theorem ochenta {u w : Nat} (e : 8*w+16=81*u+81) : w%81=79 := by
  have d : w+81*(7*w+14)=81*(71*u+70)+79 := by omega
  have r := congrArg (fun x => x%81) d
  simpa [Nat.add_mod] using r

theorem veinte {u x : Nat} (e : 27*u+23=16*x) : x%27=20 := by
  have d : x+27*(13*x)=27*(22*u+18)+20 := by omega
  have r := congrArg (fun x => x%27) d
  simpa [Nat.add_mod] using r

theorem restos {n w x : Nat} (p : Previo n w) (l : w=2*x)
    (h : 3*n<2*x) (b : x%27=20) : x%81=20 ∨ x%81=47 := by
  unfold Previo at p
  have r : x%81%27=20 := by rw [Nat.mod_mod_of_dvd _ (by decide : 27∣81),b]
  have d : x%81=20 ∨ x%81=47 ∨ x%81=74 := by
    have := Nat.mod_lt x (by decide : 0<81)
    generalize x%81=y at r this ⊢
    omega
  rcases d with a|a|a
  · exact .inl a
  · exact .inr a
  have t : w%81=67 := by rw [l,Nat.mul_mod,a]
  have := p.2 t
  omega

theorem opciones {n w x u v a z : Nat} (p : Previo n w) (b : u<n) (hx : n≤x)
    (d : z≠w) (s : 3*u+1=2*v) (r : 3*v+1=2*a)
    (i : a=2*z ∨ 3*a+1=2*z) (j : z=2*x ∨ 3*z+1=2*x)
    (k : w=2*x ∨ 3*w+1=2*x) :
    a=2*z ∧ 3*z+1=2*x ∧ w=2*x := by
  rcases j with j|j
  · rcases i with i|i
    · omega
    rcases k with k|k
    · omega
    have e : 3*a=3*(2*w)+1 := by omega
    have c := congrArg (fun t => t%3) e
    simp [Nat.add_mod] at c
  rcases k with k|k
  · rcases i with i|i
    · exact ⟨i,j,k⟩
    exact (p.1 (ochenta (u:=u) (by omega))).elim
  omega

theorem unica {n w x u : Nat} (p : Previo n w) (t : T w=x)
    (sw : Sin 4 n w) (sx : Sin 4 n x) (b : u<n) (f : iterar 4 u=x) :
    27*u+23=16*x ∧ 3*n<2*x ∧ 16*x<27*n ∧ (x%81=20 ∨ x%81=47) := by
  let v := T u
  let a := T v
  let z := T a
  have e : T z=x := f
  have hu : n≤v := sx 3 (by decide) v f
  have ha : n≤a := sx 2 (by decide) a f
  have hz : n≤z := sx 1 (by decide) z f
  have hx : n≤x := sx 0 (by decide) x rfl
  have d : z≠w := by
    intro r
    have h := sw 3 (by decide) u r
    omega
  have s : 3*u+1=2*v := by
    have g : Paso u v (u%2) := marcha u
    unfold Paso at g
    omega
  have r : 3*v+1=2*a := by
    have g : Paso v a (v%2) := marcha v
    unfold Paso at g
    omega
  have i : Paso a z (a%2) := marcha a
  have j := marcha z
  have k := marcha w
  rw [e] at j
  rw [t] at k
  have i' : a=2*z ∨ 3*a+1=2*z := i.imp And.right And.right
  have j' : z=2*x ∨ 3*z+1=2*x := j.imp And.right And.right
  have k' : w=2*x ∨ 3*w+1=2*x := k.imp And.right And.right
  have l := opciones p b hx d s r i' j' k'
  have m : 27*u+23=16*x := by omega
  exact ⟨m,by omega,by omega,restos p l.2.2 (by omega) (veinte m)⟩

theorem inversa {n x : Nat} (b : x%27=20) (t : 16*x<27*n) :
    ∃ u, 0<u ∧ u<n ∧ iterar 4 u=x := by
  let s := x/27
  have h : x=27*s+20 := by unfold s; omega
  refine ⟨16*s+11,by omega,by omega,?_⟩
  have e (a b : Nat) (c : 3*a+1=2*b) : T a=b := by unfold T; split <;> omega
  have d (a : Nat) : T (2*a)=a := by unfold T; split <;> omega
  change T (T (T (T (16*s+11))))=x
  rw [e (16*s+11) (24*s+17) (by omega),e (24*s+17) (2*(18*s+13)) (by omega),
    d (18*s+13),e (18*s+13) x (by omega)]

theorem caracterizacion {n H k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (hk : k≤H) (a : 21<k) (no : ¬Visita n k 1) :
    Puntual n k ↔ (iterar k n%81=20 ∨ iterar k n%81=47) ∧
      3*n<2*iterar k n ∧ 16*iterar k n<27*n := by
  constructor
  · obtain _|k := k
    · omega
    have w := (conservar tablas.1 hn l hk no k (by omega) (by omega)).2
    have s := (conservar tablas.1 hn l hk no (k+1) (by omega) (by omega)).2
    rintro ⟨j,b,u,_,r,t⟩
    have j4 : j=4 := by
      by_cases e : j<4
      · exact (Nat.not_le_of_gt r (s j e u t)).elim
      omega
    subst j
    obtain ⟨_,q,v,o⟩ := unica (antes hn l (by omega) (by omega) no)
      (ultimo k n).1.symm w s r t
    exact ⟨o,q,v⟩
  rintro ⟨e,_,v⟩
  have b : iterar k n%27=20 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 27∣81)]
    rcases e with e|e <;> rw [e] <;> decide
  exact ⟨4,by omega,inversa b v⟩

theorem fase {n H k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (hk : k≤H) (a : 21<k) (b : k≤1617915882) (no : ¬Visita n k 1)
    (e : Puntual n k) : BandaCuatro k (peso k n) := by
  obtain ⟨t,_,v⟩ := (caracterizacion hn l hk a no).mp e
  have r : iterar k n%3=2 := by omega
  have y : ∀ j<k, ¬Visita n j 1 := by
    rintro j u ⟨i,c,g,m,o⟩
    exact no ⟨i,by omega,g,m,o⟩
  refine ⟨(Reloj.ventana hn l hk b y (by omega) hk (by omega)).2 r no,?_⟩
  apply (Nat.mul_lt_mul_right hn).mp
  have z := Nat.mul_lt_mul_of_pos_left v (Nat.two_pow_pos k)
  rw [Nat.mul_left_comm _ 16,Nat.mul_left_comm _ 27] at z
  rw [Nat.mul_assoc,Nat.mul_assoc 27]
  have := pendiente n k
  omega

#print axioms caracterizacion
#print axioms fase
#print axioms filasPrevias
#print axioms antes
#print axioms unica
#print axioms inversa
end Franjas.Intermedias
