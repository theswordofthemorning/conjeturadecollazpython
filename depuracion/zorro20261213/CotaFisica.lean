/- Gatas y Ratón. Techo exacto de la primera marca por el camino de entrada. -/
import MargenVisita
namespace Franjas.Fisica
open Salidas Reinicios AlturaVecinas Capas Plazos Cuarta Escala
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

-- Distancia al final del sufijo 010111011100. 13 deja la fila libre.
def etapa (w : Estado) : Nat :=
  match w.z,w.c,w.t,w.r.1 with
  | 1,7,13,1422 => 1
  | 2,13,26,2844 => 2
  | 1,9,71,1896 => 3
  | 1,6,20,1264 => 4
  | 1,4,13,843 => 5
  | 2,7,26,1687 => 6
  | 2,4,44,1125 => 7
  | 1,3,56,750 => 8
  | 0,7,37,500 => 9
  | 0,14,74,843 => 10
  | 0,10,22,562 | 0,10,22,673 | 0,10,76,632 => 11
  | 0,20,44,1125 | 0,20,44,1347 | 0,20,71,1264 => 12
  | _,_,_,_ => 13

def letra : Nat → Nat
  | 2 | 3 | 4 | 6 | 7 | 8 | 10 => 1
  | _ => 0

def Cota (n x : Nat) : Nat → Prop
  | 0 => 24576*x+41703≤37179*n
  | 1 => 12288*x+41703≤37179*n
  | 2 => 6144*x+41703≤37179*n
  | 3 => 3072*x+14925≤12393*n
  | 4 => 1536*x+5487≤4131*n
  | 5 => 768*x+2085≤1377*n
  | 6 => 384*x+2085≤1377*n
  | 7 => 192*x+759≤459*n
  | 8 => 96*x+285≤153*n
  | 9 => 48*x+111≤51*n
  | 10 => 24*x+111≤51*n
  | 11 => 12*x+41≤17*n
  | 12 => 6*x+41≤17*n
  | _ => True

def enlaza (s a k : Nat) : Bool := 12≤k || (s==k+1 && a==letra k)

def examinar (w : Estado) (a : Nat) : Bool :=
  let z := indice w.z w.c a
  let c := distancia w.z w.c a
  let t := cambio 4 w.t a
  let r := mover z a w.r
  let b := limitar t r
  Una.fuera w.z w.c a || tapa z c r || corte 1 t r.2 || tapa z c b ||
    (z==0 && c==11 && t==47 && enlaza (etapa w) a 0) ||
    (filas.any fun v => abarca v.toCasilla z c t b 0 && enlaza (etapa w) a (etapa v))

def comprueba (w : Estado) : Bool :=
  w.z≤4 && 0<w.c && (etapa w != 12 || (w.z==0 && w.c==20)) &&
    !(w.z==0 && w.c==11 && w.t==47) && examinar w 0 && examinar w 1

set_option maxHeartbeats 110000000 in
theorem cierre : filas.all comprueba := by decide +kernel

theorem moverCota {s k n x : Nat} (c : Cota n x s)
    (e : enlaza s (x%2) k) (r : k=12 → 6*T x+41≤17*n) : Cota n (T x) k := by
  by_cases h : 12≤k
  · by_cases u : k=12
    · subst k; exact r rfl
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 13≤k by omega)
    rw [Nat.add_comm]; trivial
  simp [enlaza,h] at e
  rw [e.1] at c
  have m := marcha x
  rw [e.2] at m
  have l : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 := by omega
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [letra,Paso,Cota] at m c ⊢ <;> omega


def Buena (n x y p q : Nat) : Prop :=
  ∃ w ∈ filas, Figura w.z w.c x y p q ∧ x%81=w.t ∧ Dentro n x w.r ∧ Cota n x (etapa w)

def Fin (n x y p q : Nat) := Marca x y p q ∧ Cota n x 0

theorem paso {n x y p q h : Nat} (hn : 500≤n) (impar : n%2=1)
    (l : Llega n x y p q (h+1)) (s : Buena n x y p q)
    (corta : Sin 4 n (T x)) :
    Fin n (T x) (T y) (p+x%2) (q+y%2) ∨
    Buena n (T x) (T y) (p+x%2) (q+y%2) := by
  obtain ⟨w,hw,f,b,d,sup⟩ := s
  have g := List.all_eq_true.mp cierre w hw
  simp only [comprueba,Bool.and_eq_true,decide_eq_true_eq] at g
  have m : Marco n (T x) (T y) := l.1 1 (by omega)
  have f' := (forma g.1.1.1.1.1 g.1.1.1.1.2 f (marcha x) (marcha y) m).1
  have d' := cubre hn f' (marcha _) m d
  have a : examinar w (x%2) := by
    rcases Nat.mod_two_eq_zero_or_one x with u|u <;> rw [u]
    · exact g.1.2
    exact g.2
  have b' := modular (x:=x) (Or.inl rfl : 4=4 ∨ 4=8)
  change x%3^4=w.t at b
  rw [b] at b'
  have r := estrechar d' corta b'
  simp only [examinar,Una.dentroPaso f m,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq] at a
  rcases a with (((c|c)|c)|c)|u
  · exact (imposible hn (sellar hn f' d' c) (avanza l)).elim
  · rw [←b'] at c
    exact (termina (Or.inl rfl) (by decide : 1≤1) c d'.2
      (fun j hj => corta j (by omega))).elim
  · exact (imposible hn (sellar hn f' r c) (avanza l)).elim
  · obtain ⟨⟨⟨ez,ec⟩,et⟩,v⟩ := c
    rw [ez,ec] at f'
    simp only [Figura,↓reduceIte] at f'
    have t : T x%81=47 := b'.trans et
    exact .inl ⟨⟨f'.1,f'.2,by omega⟩,moverCota sup v (by omega)⟩
  simp only [List.any_eq_true,abarca,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at u
  obtain ⟨v,hv,⟨⟨⟨⟨⟨⟨hz,hc⟩,ht⟩,low⟩,high⟩,_⟩,e⟩⟩ := u
  rw [←hz,←hc] at f'
  refine .inr ⟨v,hv,f',b'.trans ht.symm,
    ⟨Nat.le_trans (Nat.mul_le_mul_right n low) r.1,
     Nat.le_trans r.2 (Nat.mul_le_mul_right n high)⟩,moverCota sup e ?_⟩
  intro eq
  have j := List.all_eq_true.mp cierre v hv
  simp only [comprueba,Bool.and_eq_true] at j
  have k := j.1.1.1.2
  simp [eq] at k
  rw [k.1,k.2] at f'
  simp [Figura] at f'
  unfold Marco at m
  omega


theorem entrar {n : Nat} (e : n%2097152=1989627) : En n 21 (Buena n) := by
  let t := n/2097152
  have y : 1989627+2^21*t=n := e ▸ Nat.mod_add_div n 2097152
  have z : 1989628+2^21*t=n+1 := by omega
  obtain ⟨x,p⟩ := alzar 21 1989627 t
  obtain ⟨u,q⟩ := alzar 21 1989628 t
  rw [y,show iterar 21 1989627=4537745 by decide,show peso 21 1989627=14 by decide] at x
  rw [y,show peso 21 1989627=14 by decide] at p
  rw [z,show iterar 21 1989628=1512583 by decide,show peso 21 1989628=13 by decide] at u
  rw [z,show peso 21 1989628=13 by decide] at q
  refine ⟨filas[73]'(by decide), List.getElem_mem (by decide : 73<filas.length), ?_, ?_, ?_, ?_⟩
  · change Figura 2 4 _ _ _ _
    simp [Figura,p,q,x,u]; omega
  · change iterar 21 n%81=44; omega
  · change Dentro n (iterar 21 n) (1125,1199)
    unfold Dentro; dsimp; omega
  change 192*iterar 21 n+759≤459*n
  omega

theorem hasta {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (no : ¬Visita n i 1) (g : Punto n i) (t : iterar i n%81=47) :
    24576*iterar i n+41703≤37179*n := by
  have r := (residuo hn l).2.1
  have u := g.1
  have alcanza (j : Nat) (b : 21≤j) (c : j≤i) :
      En n j (Fin n) ∨ En n j (Buena n) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : j+1=21
      · rw [e]; exact .inr (entrar r)
      have v : En n j (Buena n) := by
        by_cases d : j=21
        · rw [d]; exact entrar r
        exact (ih (by omega) (by omega)).resolve_left
          (fun f => (g.2.2.2 j (by omega) (by omega)).2.2 f.1)
      have d := Una.desplazar81 l j (by omega)
      rw [show h-j=h-(j+1)+1 by omega] at d
      have corta : Sin 4 n (iterar (j+1) n) :=
        (conservar tablas.1 hn l a no (j+1) b c).2
      rw [(ultimo j n).1] at corta
      unfold En
      rw [(ultimo j n).1,(ultimo j (n+1)).1,(ultimo j n).2,(ultimo j (n+1)).2]
      exact paso (by omega) (by omega) d v corta
  rcases alcanza i (by omega) (Nat.le_refl i) with f|⟨w,hw,f,b,_⟩
  · exact f.2
  have j := List.all_eq_true.mp cierre w hw
  simp only [comprueba,Bool.and_eq_true] at j
  have k := j.1.1.2
  simp at k
  obtain ⟨hp,hy,_⟩ := g.2.1
  unfold Figura at f
  split at f <;> first | omega | (apply False.elim; exact k (by omega) (by omega) (by omega))

#print axioms cierre
#print axioms hasta

end Franjas.Fisica
