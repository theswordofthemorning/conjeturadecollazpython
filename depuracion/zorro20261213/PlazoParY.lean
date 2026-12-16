/- A seis quintos, desde h=11 todo par admitido de los doce tipos
   da un testigo de visita al intermedio. -/
import MinimoParY
import VisitaGiroY
namespace PlazoParY
open MinimoParY ArcoY TerminalesHuella VisitaGiroY RecorteGiroY
open RedHuellas ApoyoOmitido AntecedentesY

variable {D : Nat → Prop} {h H a b e c p n m : Nat}

theorem plazo (r : 11≤h) (u : Arco a b p n) (v : Arco e c n m)
    (x : p<2^(h+1)) (y : n<2^(h+1)) (z : m<2^(h+1)) :
    a+6+b+(e+3)≤6*h/5 := by
  have k := minimo u v
  have o := u.1
  have i := u.2.1
  have j := v.1
  by_cases s : 17≤h
  · omega
  have q : necesario (a+6+b+(e+3))<2^(h+1) := Nat.lt_of_le_of_lt k (by omega)
  have t : h=11 ∨ h=12 ∨ h=13 ∨ h=14 ∨ h=15 ∨ h=16 := by omega
  clear k x y z
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold necesario at q <;> repeat
      first | omega | split at q

theorem diez : Arco 1 1 936 296 ∧ Arco 2 0 296 281 ∧
    936<2^(10+1) ∧ 6*10/5<1+6+1+(2+3) := by
  refine ⟨?_,?_,by decide,by decide⟩
  · exact (TablaArcoY.tabla (by decide) (by decide)).mpr ⟨3,by decide,by decide⟩
  exact (TablaArcoY.tabla (by decide) (by decide)).mpr ⟨1,by decide,by decide⟩

theorem pares (r : 11≤h) (s : 6*h/5≤H)
    (w : ∀ n, D n → n<2^(h+1) → ∃ p m a b e c, p<2^(h+1) ∧ ¬D p ∧
      m<2^(h+1) ∧ Arco a b p n ∧ Arco e c n m) :
    ∀ x y, Red (2^(h+1)) H x y ↔ Recorte (2^(h+1)) H D x y := by
  apply recortar
  intro n f k
  obtain ⟨p,m,a,b,e,c,x,g,z,u,v⟩ := w n f k
  refine ⟨e,c,m,v.2,z,81*p+20,a+6+b,Or.inr ⟨p,x,g,rfl⟩,?_,Nat.le_trans (plazo r u v x k z) s⟩
  have q := (ArcoY.fecha u).2.1
  rw [show 9*(9*p+2)+2=81*p+20 by omega] at q
  omega

theorem perdidos (r : 13≤h) (s : 6*h/5≤H)
    (w : ∀ n, D n → n<2^(h+1) → ∃ p m v, ¬D p ∧
      Perdido v p (2^(h+1)) H ∧ Perdido v n (2^(h+1)) H ∧ Perdido v m (2^(h+1)) H ∧
      Anterior (9*n+2) p ∧ Anterior (9*m+2) n) :
    ∀ x y, Red (2^(h+1)) H x y ↔ Recorte (2^(h+1)) H D x y := by
  have u := Nat.le_trans ((MaximoFuente.plazo h).mpr (by omega)) s
  apply pares (by omega : 11≤h) s
  intro n f k
  obtain ⟨p,m,v,d,x,y,z,g,l⟩ := w n f k
  obtain ⟨a,b,i,_⟩ := interno y u g x.2.1
  obtain ⟨e,c,j,_⟩ := interno z u l y.2.1
  exact ⟨p,m,a,b,e,c,Nat.lt_trans x.2.1 x.1,d,Nat.lt_trans z.2.1 z.1,i,j⟩

end PlazoParY
#print axioms PlazoParY.plazo
#print axioms PlazoParY.diez
#print axioms PlazoParY.pares
#print axioms PlazoParY.perdidos
