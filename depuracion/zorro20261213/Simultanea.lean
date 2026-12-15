/- Gatas y Ratón. Primera visita simultánea con presupuestos 1 y 4. -/
import AdelantoCuatro
namespace Franjas.Simultanea
open Salidas Reinicios AlturaVecinas Capas Cuarta Plazos
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def cerrada : Nat → Nat → Nat → Banda → Bool
  | 0,z,c,r => tapa z c r
  | k+1,z,c,r =>
    tapa z c r || (z≤4 && 0<c && [0,1].all fun a =>
      let j := indice z c a
      Una.fuera z c a || cerrada k j (distancia z c a) (mover j a r))

theorem sinFusion {n x y p q h k z c : Nat} {r : Banda} (hn : 500≤n)
    (l : Llega n x y p q h) (f : Figura z c x y p q) (d : Dentro n x r)
    (b : cerrada k z c r) : False := by
  induction k generalizing x y p q h z c r with
  | zero => exact imposible hn (sellar hn f d b) l
  | succ k ih =>
    simp only [cerrada,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at b
    rcases b with b|⟨⟨z4,hc⟩,s⟩
    · exact imposible hn (sellar hn f d b) l
    have u := antes l f hc
    cases h with
    | zero => omega
    | succ h =>
      have m : Marco n (T x) (T y) := l.1 1 (by omega)
      have f' := (forma z4 hc f (marcha x) (marcha y) m).1
      have o := s (x%2) (by simp; omega)
      rw [Una.dentroPaso f m] at o
      exact ih (avanza l) f' (cubre hn f' (marcha x) m d) (by simpa using o)

def senal (z c t : Nat) : Bool :=
  (z==0 && ((c==7 && t==38) || (c==11 && [5,38,47,59].contains t) ||
    (c==14 && t==47))) || (z==1 && c==3 && t==5)

def recorta (r : Banda) : Banda := (r.1,min r.2 750)

def salida (w : Cuarta.Estado) : Bool :=
  let z := indice w.z w.c 0
  let c := distancia w.z w.c 0
  let r := recorta (mover z 0 w.r)
  let t := cambio 4 w.t 0
  !senal w.z w.c w.t && (Una.fuera w.z w.c 0 || t%3!=2 || cerrada 5 z c r ||
    (senal z c t && (r.2≤643 || t==47)))

theorem revision : Cuarta.filas.all salida := by decide +kernel

#print axioms revision

def Nueva (_n x y p q : Nat) :=
  let k := posicion x y p q
  senal k.1 k.2.1 (x%81) = true

def LlegaUno (n x y p q : Nat) :=
  Nueva n x y p q ∧ x%3=2 ∧ 2*x≤3*n ∧ (500*x≤643*n ∨ x%81=47)

theorem noVista {n x y p q : Nat} (e : Estable n x y p q) : ¬Nueva n x y p q := by
  obtain ⟨w,hw,f,b,_⟩ := e
  have v := List.all_eq_true.mp revision w hw
  simp only [salida,Bool.and_eq_true,Bool.not_eq_true'] at v
  unfold Nueva
  rw [leerFigura f,b]
  simp [v.1]

theorem ultima {n x y p q h : Nat} (hn : 500≤n) (l : Llega n x y p q (h+1))
    (e : Estable n x y p q) (v : ¬Sin 2 n (T x)) :
    LlegaUno n (T x) (T y) (p+x%2) (q+y%2) := by
  have piso := (l.1 0 (by omega)).1
  rw [iterar] at piso
  have m : Marco n (T x) (T y) := l.1 1 (by omega)
  have trio : x%2=0 ∧ T x%3=2 ∧ 2*T x≤3*n := by
    apply Classical.byContradiction
    intro o
    apply v
    intro j hj u eq
    have := m.1
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · rw [iterar] at eq; omega
    rw [iterar,iterar] at eq
    rcases marcha x with ⟨a,y⟩|⟨a,y⟩ <;> rcases marcha u with ⟨e,f⟩|⟨e,f⟩ <;> omega
  obtain ⟨w,hw,f,b,d,_⟩ := e
  have g := List.all_eq_true.mp Cuarta.cierre w hw
  simp only [Cuarta.valida,Bool.and_eq_true,decide_eq_true_eq] at g
  have f' := (forma g.1.1.1 g.1.1.2 f (marcha x) (marcha y) m).1
  have d' := cubre hn f' (marcha x) m d
  have b' := modular (x:=x) (Or.inl rfl : 4=4 ∨ 4=8)
  change x%3^4=w.t at b
  have u := Una.dentroPaso f m
  rw [b] at b'
  rw [trio.1] at f' d' b' u
  have r : Dentro n (T x) (recorta (mover (indice w.z w.c 0) 0 w.r)) := by
    refine ⟨d'.1,?_⟩
    simp only [recorta,Nat.min_def]
    split
    · exact d'.2
    omega
  have z := List.all_eq_true.mp revision w hw
  simp only [salida,u,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,
    beq_iff_eq,decide_eq_true_eq] at z
  rcases z.2 with (z|z)|⟨a,v⟩
  · omega
  · have s := avanza l
    rw [trio.1] at s
    exact (sinFusion hn s f' r z).elim
  refine ⟨?_,trio.2.1,trio.2.2,?_⟩
  · unfold Nueva
    rw [trio.1,leerFigura f',b']
    exact a
  rcases v with v|v
  · exact .inl (Nat.le_trans r.2 (Nat.mul_le_mul_right n v))
  exact .inr (b'.trans v)

def Primera (n i : Nat) := Visita n i 1 ∧ ∀ j<i, ¬Visita n j 4

theorem sinCuatro {n h j : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (u : 21≤j) (t : j<h) (sin : ¬Visita n j 4) : En n j (Estable n) := by
  have no : ¬Visita n j 1 := by
    rintro ⟨k,t,s,b,w,r⟩
    exact sin ⟨k,t,s,by omega,w,r⟩
  have excl : ¬∃ k≤j, 21<k ∧ En n k (Final n) :=
    fun z => sin ((equivalenciaMarca hn l (by omega) no).1.mpr z)
  obtain ⟨k,m,b,_,g,_,x,y,z,d,_,p,_⟩ := completa hn l
  have c : Certificado n k 4 :=
    ⟨4,m,b,by decide,by have := g.1; omega,x,y,z,Nat.le_of_lt d,p⟩
  have jk : j<k := Nat.lt_of_not_ge fun w => sin (desdeMarca w c)
  by_cases t : j=21
  · subst j; exact entrar (residuo hn l).2.1
  rcases hasta hn l (by omega) no j u (Nat.le_refl _)
    (fun s hs sj => (g.2.2.2 s (by omega) (by omega)).2.2) with w|w
  · exact (excl ⟨j,Nat.le_refl _,by omega,w⟩).elim
  exact w.1

#print axioms sinCuatro

theorem previa {n h i j : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (hi : i≤h) (v : Primera n i) (u : 21≤j) (a : j<i) : En n j (Estable n) := by
  exact sinCuatro hn l u (by omega) (v.2 j a)

theorem finalUno {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (hi : i≤h) (v : Primera n i) : 21<i ∧ En n i (LlegaUno n) := by
  obtain ⟨j,p,k,b,w,pos,c,d⟩ := v.1
  have eq : j=i := Nat.le_antisymm p (Nat.le_of_not_lt fun a =>
    v.2 j a ⟨j,Nat.le_refl _,k,by omega,w,pos,c,d⟩)
  subst j
  have e := (residuo hn l).2.1
  have a : 21<i := Nat.lt_of_not_ge fun r => by
    have := primeras e r k (by omega) w d
    omega
  refine ⟨a,?_⟩
  cases i with
  | zero => omega
  | succ i =>
    have t := Una.desplazar81 l i (by omega)
    rw [show h-i=h-(i+1)+1 by omega] at t
    unfold En
    rw [(ultimo i n).1,(ultimo i (n+1)).1,(ultimo i n).2,(ultimo i (n+1)).2]
    rw [(ultimo i n).1] at d
    exact ultima (by omega) t (previa hn l hi v (by omega) (by omega : i<i+1))
      (fun s => Nat.not_le_of_lt c (s k (by omega) w d))

theorem subir {n k j J : Nat} (u : j≤J) (v : Visita n k j) : Visita n k J := by
  obtain ⟨i,b,p,t,r⟩ := v
  exact ⟨i,b,p,by omega,r⟩

#print axioms finalUno
end Franjas.Simultanea
