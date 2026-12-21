import DobleDos

/- Dos comparaciones enteras, con índices de entrada y salida fijos. -/
set_option exponentiation.threshold 512
namespace FinalDos
open Salidas Reinicios HuellaPar ImparesSocio
variable {x V u n m d : ℕ}

def sitio (x V : ℕ) : Prop :=
  3^197 ∣ V+2 ∧ 4*(V+2)≤15*x ∧ 37*x<10*V

theorem altura (e : peso 388 x=246) (h : 0<x) :
    37*x<10*iterar 388 x := by
  have q := BasesPadres.cota 388 x
  rw [e] at q
  norm_num at q
  omega

theorem datos (h : 0<x) (p : peso n x=49) (l : n≤54)
    (s : n+d=388) (f : llega 197 d m) (v : 3^197*m≤5*2^d)
    (t : iterar n x+m=2^d*u) :
    peso 388 x=246 ∧ sitio x (iterar 388 x) := by
  have eq := PuenteFases.traslado _ _ _ _ f.1 t
  rw [f.2.1,f.2.2,←sumar n,s] at eq
  have w : peso 388 x=246 := by
    rw [←s,Cota.sumaPeso,p,misma_paridad t,f.2.2]
  have b := RelojPar.altos n x
  rw [p] at b
  have q : 2^(n-49)≤32 :=
    Nat.pow_le_pow_right (by decide : 0<2) (show n-49≤5 by omega)
  have a : 2^388*(iterar 388 x+2) ≤ 3^246*(x+32)+5*2^388 := by
    calc
      _ = 3^197*(2^n*iterar n x) + 2^n*(3^197*m) := by
        rw [eq,←s,pow_add]
        calc
          _ = 3^197*(2^n*(2^d*u)) := by ring
          _ = _ := by rw [←t];ring
      _ ≤ 3^197*(3^49*(x+32))+2^n*(5*2^d) := by
        exact Nat.add_le_add (Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
          (b.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left q x))))) (Nat.mul_le_mul_left _ v)
      _ = _ := by rw [←mul_assoc (3^197),←pow_add,←s,pow_add];ring
  have c : 3^197 ≤ iterar 388 x+2 := by
    rw [eq]
    exact Nat.le_mul_of_pos_right _ (by by_contra! r;rw [show u=0 by omega,mul_zero] at eq;omega)
  refine ⟨w,⟨⟨u,eq⟩,?_,altura w h⟩⟩
  norm_num at a c
  omega

theorem sitio_grande (p : sitio x V) : 10^90<x := by
  have t : 3^197≤V+2 := Nat.le_of_dvd (by omega) p.1
  have b := p.2.1
  norm_num at t ⊢
  omega

theorem dos_par (p : sitio x V) (e : V%2=0) :
    (∃ y>0, y<x ∧ iterar 2 y=T V) ∧
    (∀ y<x, ∀ d<2, iterar d y≠T V) := by
  have f : 2*3^2 ∣ V+2 :=
    (show Nat.Coprime 2 (3^2) by decide).mul_dvd_of_dvd_of_dvd (by omega)
      (dvd_trans (pow_dvd_pow _ (by decide : 2≤197)) p.1)
  obtain ⟨_,y,h,_,l,g⟩ := llegada (by decide : 1≤2) f
  have a := p.2.1
  have b := p.2.2
  norm_num at g
  refine ⟨⟨y,h,by omega,l⟩,?_⟩
  intro z t i r
  rw [T,ite_eq_left e]
  interval_cases i
  · change z≠V/2
    omega
  · change T z≠V/2
    unfold T;split <;> omega

theorem sesenta_cuatro (p : sitio x V) :
    ∃ y>0, y<x ∧ iterar 64 y=T V := by
  obtain ⟨v,t⟩ : 3^(2*20+1)∣V+2 :=
    dvd_trans (pow_dvd_pow _ (by decide : 2*20+1≤197)) p.1
  obtain ⟨g,a,e⟩ := doble t (by omega)
  have b := p.2.1
  refine ⟨_,g,lt_of_le_of_lt a ?_,e⟩
  unfold largo
  norm_num at t ⊢
  omega

theorem comun (p : sitio x V) :
    ∃ y>0, 10000*y<x ∧ iterar 298 y=T V := by
  obtain ⟨v,t⟩ := p.1
  obtain ⟨g,a,e⟩ := doble (h:=98) t (by omega)
  have b := p.2.1
  refine ⟨_,g,lt_of_le_of_lt (Nat.mul_le_mul_left 10000 a) ?_,e⟩
  unfold largo
  norm_num at t ⊢
  omega

theorem paso389 (p : sitio x (iterar 388 x)) :
    (∃ y>0, 10000*y<x ∧ iterar 298 y=iterar 389 x) ∧
    (∃ y>0, y<x ∧ iterar 64 y=iterar 389 x) ∧
    cita x x 389 ∧ x < iterar 389 x ∧
    (¬cita x x 388 → ∀ i<389, ¬cita x x i) := by
  obtain ⟨y,g,h,t⟩ := comun p
  obtain ⟨z,r,s,v⟩ := sesenta_cuatro p
  have e : iterar 389 x=T (iterar 388 x) := by rw [sumar 388 1];rfl
  rw [←e] at t v
  refine ⟨⟨y,g,h,t⟩,⟨z,r,s,v⟩,⟨z,64,r,s,v⟩,?_,fun a i hi => previo a (by omega)⟩
  have b := p.2.2
  rw [e]
  unfold T;split <;> omega

#print axioms datos
#print axioms sitio_grande
#print axioms dos_par
#print axioms sesenta_cuatro
#print axioms comun
#print axioms paso389
end FinalDos
