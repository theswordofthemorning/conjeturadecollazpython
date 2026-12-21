import UltimosAltos

/- Quitar el factor k+1 de la condición de tamaño. Se registra como
   excepción un término aditivo normalizado grande en una de las dos rutas. -/
namespace MargenNatural
open Salidas Reinicios PrecioLibre PrecioNatural

def exceso (n x t : Nat) := 3^peso n x*(x+t) ≤ 2^n*iterar n x
def libre (n x : Nat) := ∀ d y, 0<y → y<x → iterar d y≠iterar n x

theorem factor : ∀ a b c f : Nat,
      2^(min a b)*3^(min c f)*(2^(a-b)*3^(c-f))=2^a*3^c := by
  intro a b c f
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.pow_add,
      show min a b+(a-b)=a by omega,show min c f+(c-f)=c by omega]

theorem escalar {d n w p : Nat} (h : 2^n*3^p<2^d*3^w) :
    2^(n-d)*3^(p-w)<2^(d-n)*3^(w-p) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(min n d)*3^(min p w))
  rw [factor,Nat.min_comm n d,Nat.min_comm p w,factor]
  exact h

theorem margen {d n w p x t : Nat} (h : 2^n*3^p<2^d*3^w)
    (g : 2^(n-d)*3^(p-w)*t≤x) :
    2^n*3^p*(x+t)≤2^d*3^w*x := by
  have r:=Nat.mul_le_mul_left (2^(min n d)*3^(min p w))
    (VentanaBandas.separar (escalar h) g)
  rw [←Nat.mul_assoc,factor,←Nat.mul_assoc,Nat.min_comm n d,Nat.min_comm p w,factor] at r
  exact r

theorem exceso_mas {i n x t : Nat} (h : i≤n) (e : exceso i x t) :
    exceso n x t := by
  unfold exceso at *
  rw [←Nat.add_sub_of_le h,IntervaloVisita.suma,sumar,Nat.pow_add,Nat.pow_add]
  rw [Nat.mul_comm (3^peso i x),Nat.mul_assoc,Nat.mul_assoc (2^i)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ e)
    (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (GiroMinimo.piso _ _))

theorem grande {n x i : Nat} (a : libre n x) (p : 0<x) (e : i≤n) :
    x≤iterar i x := by
  apply Nat.le_of_not_gt
  intro r
  exact a (n-i) _ (IntervaloVisita.sigue _ _ p) r (by rw [←sumar,Nat.add_sub_of_le e])

theorem poca_altura {n x L : Nat}
    (a : libre n x) (q : ¬alta n x) (h : n≤L) (s : 2^L≤x) :
    exceso n x (2^(L-n)) := by
  unfold alta at q
  simp only [Classical.not_forall,Nat.not_le] at q
  obtain ⟨i,e,r⟩:=q
  apply exceso_mas e
  have t : 3^peso i x*2^(L-n)≤x := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt r))
    rw [←Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) s
  exact Nat.le_trans (VentanaBandas.separar r t) (Nat.mul_le_mul_left _
    (grande a (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) s) e))

theorem marca {n d w p x z y t : Nat}
    (h : 2^d*3^w<2^n*3^p) (g : 2^(d-n)*3^(w-p)*t≤x)
    (a : x≤y) (b : 3^p*y≤2^d*z) :
    3^w*(x+t)≤2^n*z := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=d) (by decide : 0<2))
  rw [←Nat.mul_assoc]
  apply Nat.le_trans (margen h g)
  rw [Nat.mul_assoc,Nat.mul_left_comm (2^d)]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ a) b)

theorem cerrada_libre {n u x L : Nat} (a : libre n x) (b : ¬abierta n u x)
    (g : 2^n*3^u≤2^L) (s : 2^L≤x) : exceso n x (2^(L-n)) := by
  have f : 2^n≤2^L := Nat.le_trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) g
  have h:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp f
  by_cases q : alta n x
  · have e : pase n (peso n x) u x (iterar n x) :=
      Classical.byContradiction (fun t=>b ⟨q,t⟩)
    obtain ⟨d,y,c,v,r⟩:=e
    have i : 0<y := by
      have x0:=Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) s
      have z:=IntervaloVisita.sigue n x x0
      cases y with
      | zero => rw [BandasLibres.cero] at c; omega
      | succ y => omega
    have l : x≤y := Nat.le_of_not_gt (fun k=>a _ _ i k c)
    have m:=GiroMinimo.piso d y
    rw [c] at m
    have j:=Nat.lt_of_le_of_ne r.1 (fun k=>Nat.not_lt_of_ge l (r.2 k))
    have o:=escalar j
    by_cases w : peso d y≤peso n x
    · apply marca j _ l m
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt o))
      rw [Nat.sub_eq_zero_of_le w,Nat.pow_zero,Nat.mul_one,←Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) s
    have u0 : 2^(d-n)*3^(peso n x-peso d y)≤3^u := by
      by_cases d0 : n≤d
      · rw [Nat.sub_eq_zero_of_le d0,Nat.pow_zero,Nat.one_mul] at o
        exact Nat.le_trans (Nat.le_of_lt o) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.sub_eq_zero_of_le (by omega : d≤n),Nat.sub_eq_zero_of_le
         (by omega : peso n x≤peso d y),Nat.pow_zero,Nat.one_mul]
      exact Nat.pow_pos (by decide)
    have v0 : 2^(d-n)*3^(peso n x-peso d y)*(n+1)≤x := by
      apply Nat.le_trans (Nat.mul_le_mul u0 (show n+1≤2^n from Nat.lt_two_pow_self))
      rw [Nat.mul_comm]
      exact Nat.le_trans g s
    have xx:=marca j v0 l m
    have rr:=cota (n:=n) (fun i l=>q i (by omega))
    have :=Nat.le_of_mul_le_mul_left (Nat.le_trans xx rr) (Nat.pow_pos (by decide))
    omega
  exact poca_altura a q h s

theorem limite {n w u x z d p : Nat} (g : 2^d≤2^n*3^u) (f : 2^n≤x)
    (a : 2^n*z≤3^w*(x+n)) (b : 2*x*3^p≤3*(2^d*z)) : p≤w+u := by
  have t : n<x := Nat.lt_of_lt_of_le Nat.lt_two_pow_self f
  apply presupuesto_margen a b (Nat.le_refl d)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ g)
  rw [Nat.mul_assoc 2, Nat.mul_left_comm 2 (2^n*3^u)]
  exact Nat.mul_lt_mul_of_pos_left (by omega)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem visita {n u x L d y : Nat} (a : abierta n u x) (g : 2^n*3^u≤2^L) (s : 2^L≤x)
    (t : 2^d≤2^n*3^u)
    (c : IntervaloVisita.llega x (iterar n x) d d y)
    (b : IntervaloVisita.breve x (iterar n x) d d) :
    n<d ∧ exceso d y (2^(L-d)) := by
  have m:=Nat.le_trans g s
  have f : 2^n≤x := Nat.le_trans (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (by decide))) m
  have r:=GiroMinimo.piso n x
  have z : x≤iterar n x := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ (a.1 n (Nat.le_refl _))) r)
    (Nat.pow_pos (by decide))
  obtain ⟨_,i,j⟩:=IntervaloVisita.base c b z
  have p:=limite t f (cota (n:=n) (fun i l=>a.1 i (by omega)))
    (Nat.le_trans (Nat.mul_le_mul_right _ i) j)
  have l : 2^n*3^peso d y<2^d*3^peso n x := by
    apply Nat.lt_of_not_ge
    intro h
    exact a.2 ⟨d,y,c.2.2.1,p,h,fun _=>c.2.1⟩
  have v:=escalar l
  have yy:=c.2.1
  have e:=c.2.2.1
  have g0:=Nat.le_trans t g
  have d0:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp g0
  have w0 : peso n x<peso d y := by
    apply Nat.lt_of_not_ge
    intro q
    have q0 : 2^(n-d)*3^(peso d y-peso n x)*d≤x := by
      rw [Nat.sub_eq_zero_of_le q,Nat.pow_zero,Nat.mul_one]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self))
      rw [←Nat.pow_add]
      apply Nat.le_trans _ s
      exact Nat.pow_le_pow_right (by decide) (by
        have o:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
          (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) g)
        omega)
    have h:=marca (x:=x) l q0 (Nat.le_refl _) r
    rw [←e] at h
    have b0:=IntervaloVisita.techo c b
    rw [←e] at b0
    have r0:=Nat.le_trans (Nat.mul_le_mul_left 3 h) b0
    rw [Nat.mul_left_comm 3 (3^peso d y)] at r0
    have :=Nat.le_of_mul_le_mul_left r0 (Nat.pow_pos (by decide))
    have :=UltimoImpar.tope d y
    omega
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt w0),Nat.pow_zero,Nat.mul_one] at v
  have nd : n<d := by
    apply Nat.lt_of_not_ge
    intro r0
    rw [Nat.sub_eq_zero_of_le r0,Nat.pow_zero] at v
    exact Nat.not_le_of_gt v (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have k : 2^(n-d)*3^(peso d y-peso n x)*2^(L-d)≤x := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt v))
    rw [←Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) s
  refine ⟨nd,?_⟩
  unfold exceso
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_of_lt yy) _))
    (marca l k (Nat.le_refl _) r)

theorem hasta {n u x L : Nat} (a : abierta n u x)
    (g : 2^n*3^u≤2^L) (s : 2^L≤x) : orden n n x := by
  intro d hd y p h e
  have c : IntervaloVisita.llega x (iterar n x) d d y :=
    ⟨p,h,e,UltimoImpar.tope _ _⟩
  obtain ⟨l,q,v,m,b⟩:=IntervaloVisita.elegir c
  have t : 2^l≤2^n*3^u := Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have c0 : IntervaloVisita.llega x (iterar n x) l l v :=
    ⟨m.1,m.2.1,m.2.2.1,UltimoImpar.tope _ _⟩
  have b0 : IntervaloVisita.breve x (iterar n x) l l := by
    intro i u z r
    exact b i u z ⟨r.1,r.2.1,r.2.2.1,Nat.le_trans r.2.2.2 q⟩
  have :=(visita a g s t c0 b0).1
  omega

theorem inyectar {n u x y L : Nat} (a : abierta n u x) (b : abierta n u y)
    (g : 2^n*3^u≤2^L) (s : 2^L≤x) (t : 2^L≤y)
    (e : iterar n x=iterar n y) : x=y := by
  have p : 0<2^L := Nat.pow_pos (by decide)
  rcases Nat.lt_trichotomy x y with z|r|z
  · exact False.elim (hasta b g t n (Nat.le_refl _) x (by omega) z e)
  · exact r
  · exact False.elim (hasta a g s n (Nat.le_refl _) y (by omega) z e.symm)

theorem alargar {n u x X L : Nat} (a : abierta n u x) (s : X≤x)
    (p : UltimosAltos.tramo X (iterar n x) (L-n)) :
    UltimosAltos.tramo X x L := by
  intro i l
  by_cases v : i≤n
  · apply Nat.le_trans s
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=i) (by decide : 0<2))
    exact Nat.le_trans (Nat.mul_le_mul_right _ (a.1 i v)) (GiroMinimo.piso _ _)
  have e:=p (i-n) (by omega)
  rw [←sumar,Nat.add_sub_of_le (by omega : n≤i)] at e
  exact e

#print axioms cerrada_libre
#print axioms visita
#print axioms hasta
#print axioms inyectar
#print axioms alargar

end MargenNatural
