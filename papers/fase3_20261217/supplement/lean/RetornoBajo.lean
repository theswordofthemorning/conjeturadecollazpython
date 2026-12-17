/- Hasta el retorno basta el marco. No se impone una fusión posterior. -/
import PrefijoVecinas
namespace Franjas
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def Regresa (n x y p q h : Nat) : Prop :=
  (∀ i ≤ h, Marco n (iterar i x) (iterar i y)) ∧
  iterar h y=iterar h x+1 ∧ p+peso h x=q+peso h y

theorem andar {n x y p q h : Nat} (l : Regresa n x y p q (h+1)) :
    Regresa n (T x) (T y) (p+x%2) (q+y%2) h := by
  refine ⟨fun i hi => l.1 (i+1) (by omega),l.2.1,?_⟩
  have e := l.2.2
  rw [peso,peso] at e
  omega

theorem previo {n x y p q z c h : Nat} (l : Regresa n x y p q h)
    (f : Figura z c x y p q) (d : z≠1 ∨ c≠1) : 0<h := by
  cases h with
  | zero =>
    simp only [Regresa,iterar,peso,Nat.add_zero] at l
    unfold Figura at f
    split at f
    · omega
    · have : z=1 := by omega
      rw [this] at f
      simp at f
      omega
  | succ => omega

theorem sinVuelta {n x y p q h : Nat} (hn : 500≤n) (r : Preso n x y p q)
    (l : Regresa n x y p q h) : False := by
  induction h generalizing x y p q with
  | zero =>
    obtain ⟨z,c,f,_,w,g,_⟩ := r
    have d : z≠1 ∨ c≠1 := by
      by_cases hz : z=1
      · by_cases hc : c=1
        · rw [hz,hc] at g
          exact False.elim (List.not_mem_nil (a:=w) g)
        exact .inr hc
      exact .inl hz
    exact (Nat.lt_irrefl 0) (previo l f d)
  | succ h ih =>
    exact ih (mantiene hn (l.1 0 (by omega)) (marcha x) (marcha y)
      (l.1 1 (by omega)) r) (andar l)

def evita : Nat → Nat → Nat → Banda → Bool
  | 0,_,_,_ => true
  | k+1,z,c,w => [0,1].all fun a =>
      let j := indice z c a
      let d := distancia z c a
      let t := mover j a w
      tapa j d t || ((j != 1 || d != 1) && evita k j d t)

theorem inicioLargo : evita 21 1 1 (500,500) = true := by decide +kernel

theorem veintiuno {n k z c x y p q h r : Nat} {igual : Bool} {w : Banda}
    (hn : 500 ≤ n) (l : Regresa n x y p q h) (hh : 0<h)
    (f : Figura z c x y p q) (t : Dentro n x w)
    (g : fuerza k z c w r igual) (e : evita k z c w) :
    igual ∧ k<h ∧ Coincide k x r := by
  induction k generalizing z c x y p q h r w igual with
  | zero => exact ⟨g,hh,trivial⟩
  | succ k ih =>
    simp only [fuerza,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨hz,hc⟩,s⟩ := g
    cases h with
    | zero => omega
    | succ h =>
      have m : Marco n (T x) (T y) := l.1 1 (by omega)
      have f' := (forma hz hc f (marcha x) (marcha y) m).1
      have t' := cubre hn f' (marcha x) m t
      have b : x%2 ∈ [0,1] := by simp; omega
      have v := List.all_eq_true.mp s (x%2) b
      rw [evita] at e
      have u := List.all_eq_true.mp e (x%2) b
      simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne] at u
      rcases u with a|⟨d,c⟩
      · exact (sinVuelta hn (sellar hn f' t' a) (andar l)).elim
      rcases Bool.or_eq_true_iff.mp v with a|a
      · exact (sinVuelta hn (sellar hn f' t' a) (andar l)).elim
      obtain ⟨a,b,d⟩ := ih (andar l) (previo (andar l) f' d) f' t' a c
      simp only [Bool.and_eq_true,beq_iff_eq] at a
      exact ⟨a.1,by omega,a.2,d⟩

def cortaVuelta : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,n,x,y,_,_ => fuera n x y
  | k+1,n,x,y,p,q => fuera n x y ||
    ((p != q || y != x+1) && cortaVuelta k n (T x) (T y) (p+x%2) (q+y%2))

def ensaya (n : Nat) := cortaVuelta 22 n (T n) (T (n+1)) (n%2) ((n+1)%2)
theorem chicas : (List.range 498).all (fun i => ensaya (i+2)) = true := by decide +kernel

def Amplio (n x y p q h : Nat) :=
  (∀ i ≤ h, n ≤ iterar i x ∧ 2*iterar i x ≤ 17*n+84 ∧ 2*iterar i y ≤ 17*n+84) ∧
  iterar h y=iterar h x+1 ∧ p+peso h x=q+peso h y

theorem chica {k n x y p q h : Nat} (l : Amplio n x y p q h)
    (g : cortaVuelta k n x y p q) : False := by
  induction k generalizing x y p q h with
  | zero =>
    have m : n≤x ∧ 2*x≤17*n+84 ∧ 2*y≤17*n+84 := l.1 0 (by omega)
    simp only [cortaVuelta,fuera,Bool.or_eq_true,decide_eq_true_eq] at g
    omega
  | succ k ih =>
    have m : n≤x ∧ 2*x≤17*n+84 ∧ 2*y≤17*n+84 := l.1 0 (by omega)
    simp only [cortaVuelta,fuera,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,bne_iff_ne] at g
    rcases g with g|⟨a,b⟩
    · omega
    cases h with
    | zero => simp only [Amplio,iterar,peso] at l; omega
    | succ h =>
      have d := l.2.2
      rw [peso,peso] at d
      exact ih (h:=h) ⟨fun i hi => l.1 (i+1) (by omega),l.2.1,by omega⟩ b

theorem mayor {n h : Nat} (hn : 1<n) (hh : 0<h) (l : Amplio n n (n+1) 0 0 h) : 500≤n := by
  apply Nat.le_of_not_lt
  intro b
  have g := List.all_eq_true.mp chicas (n-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega)] at g
  cases h with
  | zero => omega
  | succ h =>
    have d := l.2.2
    rw [peso,peso] at d
    unfold ensaya at g
    exact chica (h:=h) ⟨fun i hi => l.1 (i+1) (by omega),l.2.1,by omega⟩ g

theorem residuoVuelta {n h : Nat} (hn : 1<n) (hh : 0<h)
    (l : Regresa n n (n+1) 0 0 h) :
    21<h ∧ n%2097152=1989627 ∧ 65536*iterar 16 (n+1) = 531441*n+2748341 := by
  have j := mayor hn hh ⟨fun i hi => by
    have z := l.1 i hi
    unfold Marco at z
    omega,l.2⟩
  obtain ⟨_,a,b⟩ := veintiuno j l hh (by simp [Figura]) (by simp [Dentro]) unico inicioLargo
  have e := identidad b
  rw [show peso 21 1989627 = 14 by decide +kernel,
      show iterar 21 1989627 = 4537745 by decide +kernel] at e
  have v := mod_entrada (m:=iterar 21 n) (n:=n) e
  have en := Nat.mod_add_div n 2097152
  rw [v] at en
  refine ⟨a,v,?_⟩
  have w := (alzar 16 23548 (30+32*(n/2097152))).1
  rw [show peso 16 23548=12 by decide +kernel,show iterar 16 23548=190988 by decide +kernel,
      show 23548+2^16*(30+32*(n/2097152))=n+1 by omega] at w
  omega

theorem alturaVuelta {n h : Nat} (hn : 1<n) (hh : 0<h)
    (y : iterar h (n+1)=iterar h n+1) (p : peso h n=peso h (n+1))
    (b : ∀ i≤h, n≤iterar i n) :
    ∃ i≤h, 531441*n+2748341 ≤ 65536*max (iterar i n) (iterar i (n+1)) := by
  apply Classical.byContradiction
  intro r
  have techo (i : Nat) (hi : i≤h) :
      65536*max (iterar i n) (iterar i (n+1)) < 531441*n+2748341 :=
    Nat.lt_of_not_ge (fun e => r ⟨i,hi,e⟩)
  have g := mayor hn hh ⟨fun i hi => by have := techo i hi; have := b i hi; omega,
    y,by rw [p]⟩
  have l : Regresa n n (n+1) 0 0 h := by
    refine ⟨fun i hi => ?_,y,by rw [p]⟩
    unfold Marco
    have := techo i hi
    have := b i hi
    omega
  obtain ⟨a,_,e⟩ := residuoVuelta hn hh l
  exact r ⟨16,by omega,by omega⟩

#print axioms residuoVuelta
#print axioms alturaVuelta
end Franjas
