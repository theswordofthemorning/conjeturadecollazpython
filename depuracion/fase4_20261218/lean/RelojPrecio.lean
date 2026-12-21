import PrimerGlobal
import BrechaDoble

/- Un precio puede presentarse con cualquier número de tritos. La
   comparación con la primera cita física libera ambos relojes. -/
namespace RelojPrecio
open Reinicios Salidas PrecioLibre PrecioNatural UltimaAltura CimaCiclo

def mejora (x j : Nat) := ∃ u,pase j (peso j x) u x (iterar j x)

theorem persiste {x j : Nat} (a : mejora x j) (k : Nat) : mejora x (j+k) := by
  obtain ⟨u,p⟩:=a
  exact ⟨u,by rw [sumar,IntervaloVisita.suma]; exact PrecioLibre.sigue p k⟩

theorem piso {x j : Nat} (a : ¬mejora x j) : alta j x := by
  intro i h
  apply Nat.le_of_not_gt
  intro e
  have p : mejora x i:=by
    refine ⟨0,0,iterar i x,rfl,by simp [peso],?_⟩
    simp [precio,peso,Nat.le_of_lt e,Nat.ne_of_lt e]
  apply a
  rw [←Nat.add_sub_of_le h]
  exact persiste p _

theorem compite {x j d y z : Nat} (a : iterar d y=z)
    (r : precio j (peso j x) d (peso d y) x y)
    (b : 2^j*z≤3^peso j x*(x+j)) : y≤x+j := by
  have f:=GiroMinimo.piso d y
  rw [a] at f
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos
    (Nat.pow_pos (n:=j) (by decide : 0<2)) (Nat.pow_pos (n:=peso d y) (by decide : 0<3)))
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ f)
  rw [Nat.mul_left_comm (2^j)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ b)
    (by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ r.1)

theorem unico {x y j d : Nat} (a : ¬mejora x j) (b : ¬mejora y d)
    (e : iterar j x=iterar d y) : x=y := by
  have r : ¬precio j (peso j x) d (peso d y) x y :=
    fun h=>a ⟨peso d y,d,y,e.symm,by omega,h⟩
  have s : ¬precio d (peso d y) j (peso j x) y x :=
    fun h=>b ⟨peso j x,j,x,e,by omega,h⟩
  unfold precio at r s
  omega

theorem compara {x j d w p z : Nat} (h : 214322≤x) (f : j≤448) (u : d≤448)
    (c : 2^j*z≤3^w*(x+448)) (r : 3^p*x≤2^d*z) :
    2^j*3^p≤2^d*3^w := by
  apply Nat.le_of_not_gt
  intro v
  apply Nat.not_le_of_lt (BrechaDoble.brecha h u f v)
  rw [Nat.mul_assoc,Nat.mul_assoc (2^d)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ r)
    (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ c)

theorem de_fisico {x j B : Nat} (h : 214322≤x) (b : x+448≤B)
    (g : agotada 448 B) (f : ¬visita x j) : ¬mejora x j := by
  have e : alta 448 x → False:=g x (by omega) (by omega)
  have q : MargenNatural.libre j x:=fun d y p r eq=>f ⟨y,d,p,r,eq⟩
  have a : alta (min j 448) x:=by
    apply Classical.byContradiction
    intro t
    obtain ⟨i,v,w⟩:=bajar PrimerGlobal.ancho (by omega : 128724≤x) (by omega) t
    exact Nat.not_le_of_lt w (MargenNatural.grande q (by omega) (by omega))
  have l : j<448:=by
    apply Nat.lt_of_not_ge
    intro z
    rw [Nat.min_eq_right z] at a
    exact e a
  rw [Nat.min_eq_left (by omega)] at a
  rintro ⟨_,d,y,v,_,r⟩
  obtain ⟨i,s,t,w,p⟩:=acortar v r
  have z:=PrecioNatural.cota (n:=j) (fun i hi=>a i (by omega))
  have k:=compite w p z
  have o : 0<s:=by
    have hz:=IntervaloVisita.sigue j x (by omega)
    by_cases u : s=0
    · rw [u,BandasLibres.cero] at w
      omega
    omega
  have d0 : i<448:=Nat.lt_of_not_ge fun z=>g s o (by omega) (prefijo t z)
  apply f
  refine ⟨s,i,o,?_,w⟩
  apply Nat.lt_of_not_ge
  intro u
  have g0:=GiroMinimo.piso i s
  rw [w] at g0
  have u0:=compara h (by omega : j≤448) (by omega : i≤448)
    (Nat.le_trans z (Nat.mul_le_mul_left _ (show x+j≤x+448 by omega)))
    (Nat.le_trans (Nat.mul_le_mul_left _ u) g0)
  exact Nat.not_lt_of_ge u (p.2 (Nat.le_antisymm p.1 u0))

theorem de_precio {x j B : Nat} (h : 214322≤x) (b : x≤B)
    (g : agotada 448 B) (f : ¬mejora x j) : ¬visita x j := by
  have l : j<448:=Nat.lt_of_not_ge fun z=>g x (by omega) b (prefijo (piso f) z)
  rintro ⟨y,d,p,q,e⟩
  obtain ⟨i,_,u,v,r⟩:=IntervaloVisita.elegir
    (show IntervaloVisita.llega x (iterar j x) (peso d y) d y from ⟨p,q,e,Nat.le_refl _⟩)
  have t:=IntervaloVisita.altura v r
  obtain ⟨o,m,c,_⟩:=v
  have a:=alcanza (D:=448) PrimerGlobal.ancho (by omega : 128724≤x) m
  have hi : i<448:=Nat.lt_of_not_ge fun z=>g u o (by omega) (a (fun k s=>t k (by omega)))
  have ai : alta i u:=by
    exact alcanza (D:=i) (X:=128724)
      (fun k s=>PrimerGlobal.ancho k (by omega)) (by omega) m t
  have z:=PrecioNatural.cota (n:=i) (fun k hk=>ai k (by omega))
  rw [c] at z
  have w:=compara h (by omega : i≤448) (by omega : j≤448)
    (Nat.le_trans z (Nat.mul_le_mul_left _ (show u+i≤x+448 by omega))) (GiroMinimo.piso j x)
  exact f ⟨peso i u,i,u,c,by omega,w,fun _=>m⟩

theorem coinciden {x B : Nat} (h : 214322≤x) (b : x+448≤B) (g : agotada 448 B)
    (j : Nat) : (¬visita x j ↔ ¬mejora x j) ∧ (¬visita x j → j<448) := by
  refine ⟨⟨de_fisico h b g,de_precio h (by omega) g⟩,fun f=>?_⟩
  exact Nat.lt_of_not_ge fun z=>g x (by omega) (by omega) (prefijo (piso (de_fisico h b g f)) z)

#print axioms persiste
#print axioms piso
#print axioms compite
#print axioms unico
#print axioms coinciden
end RelojPrecio
