import VentanaBandas

/- Usar el módulo simultáneo como denominador de todas las pendientes.
   El tiempo del visitante puede ser mayor que el del origen. -/
namespace PrecioNatural
open Salidas Reinicios PrecioLibre

def alta (n x : Nat) := ∀ i≤n, 2^i≤3^peso i x
def abierta (n u x : Nat) := alta n x ∧ ¬pase n (peso n x) u x (iterar n x)
def orden (n k x : Nat) := ∀ d≤k, ∀ y, 0<y → y<x → iterar d y≠iterar n x

theorem cota {n x : Nat} (a : ∀ i<n, 2^i≤3^peso i x) :
    2^n*iterar n x≤3^peso n x*(x+n) := by
  induction n with
  | zero => simp [iterar,peso]
  | succ n ih =>
    have h:=ih (fun i l=>a i (by omega))
    have t:=a n (by omega)
    rw [sumar,IntervaloVisita.suma,Nat.pow_succ,Nat.mul_assoc]
    simp only [iterar,peso,Nat.add_zero]
    rcases Nat.mod_two_eq_zero_or_one (iterar n x) with p|p
    · have e : 2*T (iterar n x)=iterar n x := by unfold T; split <;> omega
      rw [p, Nat.add_zero,e]
      exact Nat.le_trans h (Nat.mul_le_mul_left _ (by omega))
    have e : 2*T (iterar n x)=3*iterar n x+1 := by unfold T; split <;> omega
    rw [p,e,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^n) 3,
        Nat.pow_succ',Nat.mul_assoc,←Nat.add_assoc x n, Nat.mul_add _ _ 1,Nat.mul_one]
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 3 h) t)
      (by rw [Nat.mul_add 3 _ (3^peso n x)];
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide)) _)

theorem cae {n x : Nat} (g : 2^n*(n+1)≤x) (a : ¬alta n x) :
    ∃ i≤n, iterar i x<x := by
  induction n with
  | zero => exact False.elim (a (by intro i h; rw [show i=0 by omega]; exact Nat.le_refl _))
  | succ n ih =>
    by_cases q : alta n x
    · have b : 3^peso (n+1) x < 2^(n+1) := by
        apply Nat.lt_of_not_ge
        intro e
        apply a
        intro i hi
        by_cases l : i≤n
        · exact q i l
        rw [show i=n+1 by omega]
        omega
      refine ⟨n+1, Nat.le_refl _, Nat.lt_of_mul_lt_mul_left (a:=2^(n+1)) ?_⟩
      have r:=cota (n:=n+1) (fun i hi=>q i (by omega))
      have h:=Nat.mul_lt_mul_of_pos_left (by omega : x+(n+1)<x+(n+1+1))
               (Nat.pow_pos (n:=peso (n+1) x) (by decide : 0<3))
      have s:=VentanaBandas.separar b (Nat.le_trans
        (Nat.mul_le_mul_right _ (Nat.le_of_lt b)) g)
      exact Nat.lt_of_le_of_lt r (Nat.lt_of_lt_of_le h s)
    have m:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ n)
    obtain ⟨i,h,r⟩:=ih (Nat.le_trans (Nat.mul_le_mul m (Nat.le_succ _)) g) q
    exact ⟨i,by omega,r⟩

theorem periodos (n u x t : Nat) :
    abierta n u (x+2^n*(3^u*t)) ↔ abierta n u x := by
  have a : alta n (x+2^n*(3^u*t)) ↔ alta n x := by
    unfold alta
    refine forall_congr' fun i=>forall_congr' fun g=>?_
    rw [show 2^n*(3^u*t)=2^i*(2^(n-i)*(3^u*t)) by
      rw [←Nat.mul_assoc (2^i),←Nat.pow_add,Nat.add_sub_of_le g],(alzar i _ _).2]
  unfold abierta
  rw [a,(alzar n _ _).1,(alzar n _ _).2,←Nat.mul_assoc (3^peso n x),←Nat.pow_add,
     PrecioLibre.clase]

theorem separacion {n w u d p x h : Nat}
    (a : 2^d*3^w < 2^n*3^p) (b : p≤w+u) (g : 2^n*3^u*h≤x) :
    2^d*3^w*(x+h)≤2^n*3^p*x := by
  have q : 0<3^u := Nat.pow_pos (by decide)
  have l:=Nat.mul_lt_mul_of_pos_right a q
  have e : 2^d*3^w*3^u=2^d*3^(w+u-p)*3^p := by
    rw [Nat.mul_assoc,Nat.mul_assoc (2^d) (3^(w+u-p)),←Nat.pow_add,
        ←Nat.pow_add,Nat.sub_add_cancel b]
  rw [e,Nat.mul_right_comm (2^n)] at l
  have l0:=Nat.lt_of_mul_lt_mul_right l
  have c:=VentanaBandas.separar l0
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt l0)) g)
  apply Nat.le_of_mul_le_mul_right _ q
  rw [Nat.mul_right_comm (2^d*3^w),e,Nat.mul_right_comm (2^n*3^p),
    Nat.mul_right_comm (2^n),Nat.mul_right_comm (2^d*3^(w+u-p)),
    Nat.mul_right_comm (2^n*3^u)]
  exact Nat.mul_le_mul_right _ c

theorem visitante {n w u d p x y z : Nat}
    (a : 2^n*z≤3^w*(x+n)) (b : 3^p*y≤2^d*z)
    (e : precio n w d p x y) (f : p≤w+u) (g : 2^n*3^u*(n+1)≤x) :
    y<x := by
  rcases Nat.eq_or_lt_of_le e.1 with h|h
  · exact e.2 h
  have l : 2^n*3^p*y≤2^d*3^w*(x+n) := by
    rw [Nat.mul_assoc,Nat.mul_assoc (2^d)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ b)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ a
  have t:=Nat.mul_lt_mul_of_pos_left (by omega : x+n<x+(n+1))
    (Nat.mul_pos (Nat.pow_pos (n:=d) (by decide : 0<2)) (Nat.pow_pos (n:=w) (by decide : 0<3)))
  exact Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt l (Nat.lt_of_lt_of_le t (separacion h f g)))

theorem recuperar {n w u d p x y z : Nat}
    (a : 3^w*x≤2^n*z) (b : 3*(2^d*z)≤3^p*(3*y+p)) (c : y<x)
    (e : p≤w+u) (g : 2^n*3^u*p≤x) : precio n w d p x y := by
  refine ⟨Nat.le_of_not_gt ?_,fun _=>c⟩
  intro l
  have q : 0<3^u := Nat.pow_pos (by decide)
  have h:=Nat.mul_lt_mul_of_pos_right l q
  have i : 2^d*3^w*3^u=2^d*3^(w+u-p)*3^p := by
    rw [Nat.mul_assoc,Nat.mul_assoc (2^d) (3^(w+u-p)),←Nat.pow_add,
        ←Nat.pow_add,Nat.sub_add_cancel e]
  rw [i,Nat.mul_right_comm (2^n)] at h
  have r:=VentanaBandas.separar (Nat.lt_of_mul_lt_mul_right h) g
  have m : 2^n*3^p*(x+p)≤2^d*3^w*x := by
    apply Nat.le_of_mul_le_mul_right _ q
    rw [Nat.mul_right_comm (2^d*3^w),i,Nat.mul_right_comm (2^n*3^p),
      Nat.mul_right_comm (2^n),Nat.mul_right_comm (2^d*3^(w+u-p)),
      Nat.mul_right_comm (2^n*3^u)]
    exact Nat.mul_le_mul_right _ r
  apply Nat.not_lt_of_ge m
  rw [Nat.mul_assoc,Nat.mul_assoc (2^n)]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ a)
  rw [Nat.mul_left_comm (2^d)]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
  apply Nat.lt_of_mul_lt_mul_left (a:=3)
  rw [Nat.mul_left_comm 3 (3^p)]
  exact Nat.lt_of_le_of_lt b (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide)))

theorem estricta {n k M x : Nat} (s : 2^k<2*M) (g : M*(n+1)≤x) :
    2^k*(x+n)<2*M*x := by
  have mp : 0<M := by have :=Nat.pow_pos (n:=k) (by decide : 0<2); omega
  have m : M*n<x := by rw [Nat.mul_succ] at g; omega
  rw [Nat.mul_add]
  cases k with
  | zero =>
    have r:=Nat.le_mul_of_pos_left x mp
    have f:=Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n mp) m
    simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]
    omega
  | succ k =>
    rw [Nat.pow_succ'] at s ⊢
    have e : 2*2^k+2≤2*M := by omega
    have r:=Nat.mul_le_mul_right x e
    have f:=Nat.mul_le_mul_right n (Nat.le_of_lt s)
    rw [Nat.add_mul] at r
    rw [Nat.mul_assoc 2 M] at f
    omega

theorem presupuesto_margen {n w u k d p x z : Nat}
    (a : 2^n*z≤3^w*(x+n)) (b : 2*x*3^p≤3*(2^d*z))
    (d0 : d≤k) (m : 2^k*(x+n)<2*(2^n*3^u)*x) : p≤w+u := by
  apply Nat.le_of_not_gt
  intro e
  have c:=Nat.pow_le_pow_right (by decide : 0<3) (show w+u+1≤p from e)
  have r : 2^n*(2*x*3^p)<2^n*(2*x*3^p) := calc
    _ ≤ 2^n*(3*(2^d*z)) := Nat.mul_le_mul_left _ b
    _ = 2^d*(3*(2^n*z)) := by ac_rfl
    _ ≤ 2^k*(3*(3^w*(x+n))) := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) d0) (Nat.mul_le_mul_left _ a)
    _ = 3*3^w*(2^k*(x+n)) := by ac_rfl
    _ < 3*3^w*(2*(2^n*3^u)*x) := Nat.mul_lt_mul_of_pos_left m
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    _ = 2^n*(2*x*3^(w+u+1)) := by rw [Nat.pow_succ,Nat.pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c)
  exact Nat.lt_irrefl _ r

theorem presupuesto {n w u k d p x z : Nat} (g : 2^n*3^u*(n+1)≤x)
    (a : 2^n*z≤3^w*(x+n)) (b : 2*x*3^p≤3*(2^d*z))
    (d0 : d≤k) (s : 2^k<2*(2^n*3^u)) : p≤w+u := by
  exact presupuesto_margen a b d0 (estricta s g)

theorem corta {n k u x : Nat} (h : n≤k) (s : 2^k<2*(2^n*3^u))
    (g : 2^n*3^u*(k+1)≤x) (a : abierta n u x) : orden n k x := by
  have t:=cota (n:=n) (fun i e=>a.1 i (Nat.le_of_lt e))
  have r:=GiroMinimo.piso n x
  have z : x≤iterar n x := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ (a.1 n (Nat.le_refl _))) r) (Nat.pow_pos (by decide))
  have gr : 2^n*3^u*(n+1)≤x := Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) g
  intro d hd y y0 y1 l
  have v : IntervaloVisita.llega x (iterar n x) k d y :=
    ⟨y0,y1,l,Nat.le_trans (UltimoImpar.tope d y) hd⟩
  obtain ⟨i,e,f,m,_,q,c,j⟩:=IntervaloVisita.ventana v z
  have p:=presupuesto gr t
    (Nat.le_trans (Nat.mul_le_mul_right _ q) c) (Nat.le_trans e hd) s
  refine a.2 ⟨i,f,m.2.2.1,p,recuperar r j m.2.1 p ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans m.2.2.2 (by omega))) g

theorem cerrada {n k u x : Nat} (h : n≤k)
    (g : 2^n*3^u*(k+1)≤x) (a : ¬abierta n u x) :
    ∃ d y, 0<y ∧ y<x ∧ iterar d y=iterar n x ∧ 2^d≤2^n*3^u := by
  have v : 2^n*3^u*(n+1)≤x := Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) g
  have xp : 0<x := Nat.lt_of_lt_of_le (Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (by omega)) g
  by_cases b : alta n x
  · have t:=cota (n:=n) (fun i e=>b i (Nat.le_of_lt e))
    have p : pase n (peso n x) u x (iterar n x) :=
      Classical.byContradiction (fun m=>a ⟨b,m⟩)
    obtain ⟨d,y,l,r,f⟩:=p
    have c:=GiroMinimo.piso d y
    rw [l] at c
    have q:=Nat.le_trans f.1 (Nat.mul_le_mul_left (2^n)
      (Nat.pow_le_pow_right (by decide : 0<3) r))
    rw [Nat.pow_add,Nat.mul_comm (3^peso n x),←Nat.mul_assoc] at q
    refine ⟨d,y,?_,visitante t c f r v,l,Nat.le_of_mul_le_mul_right q (Nat.pow_pos (by decide))⟩
    have e:=IntervaloVisita.sigue n x xp
    cases y with
    | zero => rw [BandasLibres.cero] at l; omega
    | succ y => omega
  have o:=Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n:=u) (by decide : 0<3)))) v
  obtain ⟨i,l,r⟩:=cae o b
  exact ⟨n-i,iterar i x,IntervaloVisita.sigue _ _ xp,r,by rw [←sumar,Nat.add_sub_of_le l],
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))⟩

theorem equivalencia {n k u x : Nat} (h : n≤k) (s : 2^k<2*(2^n*3^u))
    (b : 2^n*3^u<2^(k+1)) (g : 2^n*3^u*(k+1)≤x) :
    abierta n u x ↔ orden n k x := by
  refine ⟨corta h s g,?_⟩
  intro o
  apply Classical.byContradiction
  intro a
  obtain ⟨d,y,p,v,e,q⟩:=cerrada h g a
  have l : d≤k := Nat.le_of_not_gt (fun t=>Nat.not_le_of_gt b
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) t) q))
  exact o d l y p v e

theorem inyectiva {n k u x y : Nat} (h : n≤k) (s : 2^k<2*(2^n*3^u))
    (g : 2^n*3^u*(k+1)≤x) (f : 2^n*3^u*(k+1)≤y)
    (a : abierta n u x) (b : abierta n u y) (e : iterar n x=iterar n y) : x=y := by
  have p : 0<2^n*3^u*(k+1) := Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (by omega)
  rcases Nat.lt_trichotomy x y with z|r|z
  · exact False.elim (corta h s f b n h x (by omega) z e)
  · exact r
  · exact False.elim (corta h s g a n h y (by omega) z e.symm)

#print axioms periodos
#print axioms corta
#print axioms cerrada
#print axioms equivalencia
#print axioms inyectiva

end PrecioNatural
