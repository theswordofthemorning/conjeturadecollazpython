/- La primera entrada en (0,11,20) ocurre antes de todo retorno equilibrado.
   Cada arista trata la altura física, incluso con H arbitrariamente grande. -/
import VisitaDatos
import RetornoBajo
namespace Franjas
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def resto (t a : Nat) := (14*(3^a*t+a))%27

def abarca (w : Casilla) (z c t : Nat) (r : Banda) (k : Nat) : Bool :=
  w.z == z && w.c == c && w.t == t && w.r.1 ≤ r.1 && r.2 ≤ w.r.2 && w.pasos ≤ k

def comprueba (w : Casilla) (a : Nat) : Bool :=
  let z := indice w.z w.c a
  let c := distancia w.z w.c a
  let t := resto w.t a
  let r := mover z a w.r
  tapa z c r ||
    (z == 0 && c == 11 && t == 20 && r.2 ≤ 761 && 7 ≤ w.pasos+1) ||
    casillas.any fun v => abarca v z c t r (w.pasos+1)

def admisible (w : Casilla) : Bool :=
  w.z ≤ 4 && 0 < w.c && (w.z != 1 || w.c != 1) &&
  (w.z != 0 || w.c != 11 || w.t != 20) && comprueba w 0 && comprueba w 1

set_option maxHeartbeats 15000000 in
theorem cobertura : casillas.all admisible = true := by decide +kernel

theorem primeraCasilla : casillas.any (fun w => abarca w 2 4 17 (1140,1141) 0) = true :=
  by decide +kernel

theorem mod27 (x : Nat) : T x % 27 = resto (x%27) (x%2) := by
  rcases marcha x with ⟨e,h⟩|⟨e,h⟩ <;>
    simp only [resto,e,Nat.pow_zero,Nat.pow_one,Nat.one_mul] <;> omega

def Marca (x y p q : Nat) := q=p+1 ∧ y=3*x+11 ∧ x%27=20
def Vecinos (x y p q : Nat) := p=q ∧ y=x+1

def Sitio (w : Casilla) (n x y p q : Nat) :=
  w ∈ casillas ∧ Figura w.z w.c x y p q ∧ x%27=w.t ∧ Dentro n x w.r

theorem ubicar {z c t k n x y p q : Nat} {r : Banda}
    (a : casillas.any (fun w => abarca w z c t r k) = true)
    (f : Figura z c x y p q) (b : x%27=t) (d : Dentro n x r) :
    ∃ w, Sitio w n x y p q ∧ w.pasos ≤ k := by
  simp only [List.any_eq_true, abarca,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  obtain ⟨w,hw,⟨⟨⟨⟨⟨hz,hc⟩,ht⟩,l⟩,u⟩,hk⟩⟩ := a
  exact ⟨w,⟨hw,by rw [hz,hc]; exact f, b.trans ht.symm,
    Nat.le_trans (Nat.mul_le_mul_right n l) d.1,
    Nat.le_trans d.2 (Nat.mul_le_mul_right n u)⟩,hk⟩

theorem pasoCasilla {w : Casilla} {n x y p q h : Nat} (hn : 500 ≤ n)
    (e : Sitio w n x y p q) (l : Regresa n x y p q (h+1)) :
    ¬Vecinos x y p q ∧ ¬Marca x y p q ∧
    ((Marca (T x) (T y) (p+x%2) (q+y%2) ∧ 500*T x ≤ 761*n ∧ 7 ≤ w.pasos+1) ∨
     ∃ v, Sitio v n (T x) (T y) (p+x%2) (q+y%2) ∧ v.pasos ≤ w.pasos+1) := by
  obtain ⟨hw,f,b,d⟩ := e
  have a := List.all_eq_true.mp cobertura w hw
  simp only [admisible,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨hz,hc⟩,nv⟩,nm⟩,a0⟩,a1⟩ := a
  have m : Marco n (T x) (T y) := l.1 1 (by omega)
  have f' := (forma hz hc f (marcha x) (marcha y) m).1
  have d' := cubre hn f' (marcha x) m d
  have a' : comprueba w (x%2) := by
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> assumption
  have b' : T x % 27 = resto w.t (x%2) := by rw [mod27,b]
  refine ⟨?_,?_,?_⟩
  · intro v
    unfold Vecinos at v
    unfold Figura at f
    split at f
    · omega
    · have : w.z = 1 := by omega
      rw [this] at f
      simp at f
      omega
  · unfold Marca; unfold Figura at f
    split at f <;> omega
  · simp only [comprueba,Bool.or_eq_true] at a'
    rcases a' with (g|g)|g
    · exact (sinVuelta hn (sellar hn f' d' g) (andar l)).elim
    · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
      obtain ⟨⟨⟨⟨ez,ec⟩,et⟩,u⟩,k⟩ := g
      rw [ez,ec] at f'
      simp only [Figura, ↓reduceIte] at f'
      exact .inl ⟨⟨f'.1,f'.2,b'.trans et⟩,Nat.le_trans d'.2 (Nat.mul_le_mul_right n u),k⟩
    · exact .inr (ubicar g f' b' d')

def En (n k : Nat) (P : Nat → Nat → Nat → Nat → Prop) :=
  P (iterar k n) (iterar k (n+1)) (peso k n) (peso k (n+1))

theorem entra {n : Nat} (e : n%2097152=1989627) :
    (∀ k, 0<k → k<21 → ¬En n k Vecinos) ∧
    ∃ w, En n 21 (Sitio w n) ∧ w.pasos ≤ 0 := by
  let t := n/2097152
  have hn : 1989627+2^21*t=n := by
    have a := Nat.mod_add_div n 2097152
    rw [e] at a
    exact a
  constructor
  · intro k hk hk' v
    have z : (List.range 21).all (fun i =>
        i == 0 || peso i 1989627 != peso i 1989628 ||
        iterar i 1989628 != iterar i 1989627 + 1) = true := by decide +kernel
    have z' := List.all_eq_true.mp z k (List.mem_range.mpr hk')
    simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at z'
    let u := 2^(21-k)*t
    have a := alzar k 1989627 u
    have b := alzar k 1989628 u
    have h : 2^k*u=2^21*t := by
      unfold u
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega : k≤21)]
    rw [h,hn] at a
    rw [h,show 1989628+2^21*t=n+1 by omega] at b
    unfold En Vecinos at v
    have eq : peso k 1989627 = peso k 1989628 := by omega
    rw [eq] at a
    omega
  · obtain ⟨x,p⟩ := alzar 21 1989627 t
    obtain ⟨y,q⟩ := alzar 21 1989628 t
    rw [hn, show iterar 21 1989627=4537745 by decide +kernel,
        show peso 21 1989627=14 by decide +kernel] at x
    rw [hn, show peso 21 1989627=14 by decide +kernel] at p
    rw [show 1989628+2^21*t=n+1 by omega,
        show iterar 21 1989628=1512583 by decide +kernel,
        show peso 21 1989628=13 by decide +kernel] at y
    rw [show 1989628+2^21*t=n+1 by omega,show peso 21 1989628=13 by decide +kernel] at q
    exact ubicar primeraCasilla (by simp [Figura,p,q,x,y]; omega) (by omega)
      (by unfold Dentro; dsimp; omega)

theorem desplazar {n h : Nat} (l : Regresa n n (n+1) 0 0 h) (k : Nat) (b : k≤h) :
    En n k (fun x y p q => Regresa n x y p q (h-k)) := by
  unfold En
  induction k with
  | zero => simpa only [iterar,peso,Nat.sub_zero] using l
  | succ k ih =>
    have f := ih (by omega)
    rw [show h-k=h-(k+1)+1 by omega] at f
    rw [(ultimo k n).1,(ultimo k (n+1)).1,(ultimo k n).2,(ultimo k (n+1)).2]
    exact andar f

def Pasado (n i : Nat) :=
  ∀ k, 21≤k → k<i → (∃ w, En n k (Sitio w n)) ∧ ¬En n k Vecinos ∧ ¬En n k Marca

def Punto (n i : Nat) :=
  28 ≤ i ∧ En n i Marca ∧ 500*iterar i n ≤ 761*n ∧ Pasado n i

theorem buscar {n h k : Nat} {w : Casilla} (hn : 500 ≤ n)
    (l : En n k (fun x y p q => Regresa n x y p q h))
    (s : En n k (Sitio w n)) (d : 21+w.pasos ≤ k) (b : Pasado n k) :
    ∃ i, i < k+h ∧ Punto n i := by
  induction h generalizing k w with
  | zero =>
    have hc := List.all_eq_true.mp cobertura w s.1
    simp only [admisible,Bool.and_eq_true,decide_eq_true_eq] at hc
    have j := previo l s.2.1 (by simpa only [Bool.or_eq_true,bne_iff_ne] using hc.1.1.1.2)
    omega
  | succ h ih =>
    obtain ⟨nv,nm,e⟩ := pasoCasilla hn s l
    have b' : Pasado n (k+1) := by
      intro j hj hj'
      by_cases a : j=k
      · subst j
        exact ⟨⟨w,s⟩,nv,nm⟩
      exact b j hj (by omega)
    have l' := andar l
    rw [← (ultimo k n).1,← (ultimo k (n+1)).1,← (ultimo k n).2,← (ultimo k (n+1)).2] at l' e
    rcases e with ⟨m,y,t⟩|⟨v,r,t⟩
    · have f : Figura 0 11 (iterar (k+1) n) (iterar (k+1) (n+1))
          (peso (k+1) n) (peso (k+1) (n+1)) := by
        simp only [Figura, ↓reduceIte]
        exact ⟨m.1,m.2.1⟩
      have j := previo l' f (.inl (by decide))
      exact ⟨k+1,by omega,by omega,m,y,b'⟩
    · obtain ⟨i,hi,fi⟩ := ih (k:=k+1) (w:=v) l' r (by omega) b'
      exact ⟨i,by omega,fi⟩

theorem cuatro (s : Nat) : iterar 4 (16*s+11) = 27*s+20 := by
  rw [iterar, paso (24*s+17) (by omega), iterar, paso (36*s+26) (by omega)]
  rw [iterar, paso (18*s+13) (by omega), iterar, paso (27*s+20) (by omega), iterar]

theorem hayRetorno {n h : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h) :
    ∃ r, 0<r ∧ r<h ∧ En n r Vecinos := by
  apply Classical.byContradiction
  intro neg
  have f : Fusion n h := ⟨by have e := l.2.2; omega,l.2.1⟩
  have rel : Relevo n h := by
    intro i hi e b
    by_cases a : i=0
    · subst i
      rw [iterar]
      omega
    exact (neg ⟨i,by omega,hi,e,b⟩).elim
  obtain ⟨i,hi,y⟩ := dieciseis hn f (fun i hi => (l.1 i hi).1) rel
  have := (l.1 i hi).2.2
  omega

theorem hastaRetorno {n h : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h) :
    1<n ∧ ∃ r, 0<r ∧ r<h ∧ Regresa n n (n+1) 0 0 r := by
  have e := (residuo hn l).2.1
  obtain ⟨r,a,b,p,y⟩ := hayRetorno hn l
  exact ⟨by omega,r,a,b,fun i hi => l.1 i (by omega),y,by rw [p]⟩

theorem visitaVuelta {n h : Nat} (hn : 1<n) (pos : 0<h) (l : Regresa n n (n+1) 0 0 h) :
    ∃ i m, i<h ∧ Punto n i ∧ 0<m ∧ 1000*m<902*n ∧
      27*m+23=16*iterar i n ∧ iterar 4 m=iterar i n ∧
      ∀ r, 0<r → En n r Vecinos → i<r := by
  obtain ⟨hh,e,_⟩ := residuoVuelta hn pos l
  obtain ⟨nv,w,s,d⟩ := entra e
  obtain ⟨i,hi,g⟩ := buscar (by omega : 500≤n) (desplazar l 21 (Nat.le_of_lt hh)) s (by omega)
    (by intro k hk hk'; omega)
  have m := g.2.1
  unfold En Marca at m
  have b := g.2.2.1
  let t := iterar i n / 27
  have x : iterar i n = 27*t+20 := by unfold t; omega
  refine ⟨i,16*t+11,by omega,g,by omega,by omega,by omega,(cuatro t).trans x.symm,?_⟩
  intro r hr v
  by_cases a : r<21
  · exact (nv r hr a v).elim
  by_cases c : r<i
  · exact ((g.2.2.2 r (by omega) c).2.1 v).elim
  have : r≠i := by
    intro j
    subst r
    unfold En Vecinos at v
    omega
  omega

theorem visita {n h : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h) :
    ∃ i m, i<h ∧ Punto n i ∧ 0<m ∧ 1000*m<902*n ∧
      27*m+23=16*iterar i n ∧ iterar 4 m=iterar i n ∧
      ∀ r, 0<r → En n r Vecinos → i<r := by
  obtain ⟨a,r,b,c,d⟩ := hastaRetorno hn l
  obtain ⟨i,m,hi,u⟩ := visitaVuelta a b d
  exact ⟨i,m,by omega,u⟩

#print axioms visitaVuelta
#print axioms cobertura
#print axioms hayRetorno
#print axioms visita
end Franjas
