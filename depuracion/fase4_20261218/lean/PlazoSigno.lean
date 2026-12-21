import MinimoAbierto
import PrecioNatural

/- Un fallo de la criba no necesita una espera posterior, si el
   origen tiene la holgura indicada. -/
namespace PlazoSigno
open Salidas Reinicios GiroMinimo PrecioLibre PrecioNatural UnSigno

def compara (d : Nat) : Bool :=
  let p:=4961*d/7863
  decide (1000*3^p≤999*2^d ∧ 2^d≤3^(p+1))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem margen {t p : Nat} (h : 3^p<2^t) (m : t≤688) : 1000*3^p≤999*2^t := by
  have e : (List.range 689).all (fun i=> decide (i=0) || compara i)=true := by decide +kernel
  have r:=List.all_eq_true.mp e t (List.mem_range.mpr (by omega))
  have a : t≠0 := by
    rintro rfl
    have := Nat.pow_pos (n:=p) (by decide : 0<3)
    simp only [Nat.pow_zero] at h
    omega
  simp [a,compara] at r
  have k : p≤4961*t/7863 :=
    Nat.le_of_not_gt fun g=>Nat.not_le_of_gt h
      (Nat.le_trans r.2 (Nat.pow_le_pow_right (by decide) g))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) k)) r.1

theorem separa {d w j p : Nat} (l : p≤w) (m : j≤688)
    (h : 2^d*3^w < 2^j*3^p) : 1000*(2^d*3^w)≤999*(2^j*3^p) := by
  have d0 : d≤j := Nat.le_of_not_gt fun g=>Nat.not_le_of_gt h (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt g))
    (Nat.pow_le_pow_right (by decide) l))
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le l
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le d0
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_right_comm (2^d) (2^t),←Nat.mul_assoc (2^d) (3^p)] at h ⊢
  have a:=margen (Nat.lt_of_mul_lt_mul_left h) (by omega)
  rw [Nat.mul_left_comm 1000,Nat.mul_left_comm 999]
  exact Nat.mul_le_mul_left _ a

theorem ordena {j x z d p w y : Nat} (a : 2^j*z≤3^w*(x+j))
    (b : 3^p*y≤2^d*z) (c : precio j w d p x y) (l : p≤w)
    (m : j≤688) (t : 999*j<x) : y<x := by
  rcases Nat.eq_or_lt_of_le c.1 with e|e
  · exact c.2 e
  have h : 2^j*3^p*y≤2^d*3^w*(x+j) := by
    rw [Nat.mul_assoc,Nat.mul_assoc (2^d)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ b)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ a
  have r:=Nat.le_trans (Nat.mul_le_mul_left 1000 h)
    (show 1000*(2^d*3^w*(x+j))≤999*(2^j*3^p)*(x+j) from by
      rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (separa l m e))
  rw [Nat.mul_left_comm 1000,Nat.mul_assoc 999,Nat.mul_left_comm 999] at r
  have :=Nat.le_of_mul_le_mul_left r (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  omega

theorem visita_directa {j x : Nat} (m : j≤688) (t : 999*j<x)
    (g : ¬abierta j 0 x) : visita x (iterar j x) := by
  have xp : 0<x := by omega
  induction j with
  | zero =>
    have p : pase 0 (peso 0 x) 0 x (iterar 0 x) := by
      apply Classical.byContradiction
      intro h
      exact g ⟨by intro i e; rw [show i=0 by omega]; exact Nat.le_refl _, h⟩
    obtain ⟨d,y,e,a,b⟩:=p
    have := b.1
    have : d=0 := by
      simp only [peso,Nat.zero_add,Nat.pow_zero,Nat.one_mul,Nat.mul_one] at *
      rw [show peso d y=0 by omega,Nat.pow_zero] at this
      exact Nat.le_zero.mp (Nat.le_of_not_gt
        fun h=>by have := Nat.pow_le_pow_right (by decide : 0<2) h; omega)
    subst d
    exact ⟨y,by change y=x at e; omega,b.2 rfl,0,e⟩
  | succ j ih =>
    by_cases a : alta j x
    · have p : pase (j+1) (peso (j+1) x) 0 x (iterar (j+1) x) := by
        by_cases h : alta (j+1) x
        · exact Classical.byContradiction fun e=>g ⟨h,e⟩
        apply MinimoAbierto.directo
        exact Nat.lt_of_not_ge fun r=>h (fun i hi=>by
          by_cases b : i≤j
          · exact a i b
          rw [show i=j+1 by omega]
          exact r)
      obtain ⟨d,y,e,l,c⟩:=p
      have b:=GiroMinimo.piso d y
      rw [e] at b
      have v:=IntervaloVisita.sigue (j+1) _ xp
      have r : 0<y := by
        cases y with
        | zero => rw [BandasLibres.cero] at e; omega
        | succ u => omega
      exact ⟨y,r,ordena (cota (n:=j+1) (fun i h=>a i (by omega))) b c l m t,d,e⟩
    obtain ⟨y,u,b,d,h⟩:=ih (by omega) (by omega) (fun s=>a s.1)
    exact ⟨y,u,b,d+1,by rw [sumar,sumar j 1,h]⟩

theorem desde {x r t j k : Nat} (g : 16≤j) (m : j+k≤688)
    (a : 0<peso j r) (b : iterar j r%3≠0)
    (s : iterar j x=iterar j r+3^(peso j r+2)*t ∧ peso j x=peso j r)
    (h : criba k j (peso j r) (iterar j r%3==1) false (iterar j x)=false)
    (l : 999*(j+k)<x) : visita x (iterar (j+k) x) := by
  obtain ⟨i,w⟩:=s
  have e : iterar j x%3=iterar j r%3 := by
    rw [i,show peso j r+2=(peso j r+1)+1 by omega,Nat.pow_succ',Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
  rw [←w,←e] at h
  apply visita_directa m l
  intro v
  apply v.2
  rw [IntervaloVisita.suma,sumar]
  exact MinimoAbierto.falla (p:=false) g m (by omega) (by omega) (by simp) h

theorem rechazo {r t k : Nat} (a : 0<peso 16 r) (b : iterar 16 r%3≠0)
    (m : 16+k≤688) (h : viva r k t=false) (q : Nat)
    (l : 999*(16+k)<base r (t+2^k*q)) :
    visita (base r (t+2^k*q)) (iterar (16+k) (base r (t+2^k*q))) := by
  have z : viva r k (t+2^k*q)=false := (viva_periodica r k t q).trans h
  exact desde (j:=16) (k:=k) (x:=base r (t+2^k*q)) (r:=r) (t:=t+2^k*q)
    (Nat.le_refl _) m a b (entrada r (t+2^k*q)) z l

#print axioms rechazo
#print axioms margen
#print axioms visita_directa
end PlazoSigno
