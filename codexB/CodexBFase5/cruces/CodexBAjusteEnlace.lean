import CodexBArranque

/- Codex B · Cambio exacto entre bits y tritos. El primer ajuste
   sirve para las sumas positivas desplazadas en uno. El segundo
   sirve para encadenar dos subfamilias sin perder índices. -/
namespace CodexBAjusteEnlace
open CodexBArranque
variable {m n a b k h d w r s f : ℕ}

theorem rectangulo (co : m.Coprime n) (p : 0<m) (q : 0<n) (e : a<m) (g : b<n) :
    ∃ u<n, ∃ v<m, a+m*u=b+n*v := by
  let z := (Nat.chineseRemainder co a b).val
  have l : z<m*n := Nat.chineseRemainder_lt_mul co a b p.ne' q.ne'
  have h : z%m=a := Eq.trans (Nat.chineseRemainder co a b).property.1 (Nat.mod_eq_of_lt e)
  have j : z%n=b := Eq.trans (Nat.chineseRemainder co a b).property.2 (Nat.mod_eq_of_lt g)
  refine ⟨z/m,(Nat.div_lt_iff_lt_mul p).mpr (by rwa [mul_comm n]),z/n,
    (Nat.div_lt_iff_lt_mul q).mpr l,?_⟩
  rw [←h,←j,Nat.mod_add_div,Nat.mod_add_div]

theorem rectangulo_pos (co : m.Coprime n) (p : 0<a) (q : 0<b) (e : a≤m) (g : b≤n) :
    ∃ u<n, ∃ v<m, a+m*u=b+n*v := by
  obtain ⟨u,f,v,h,j⟩ := rectangulo (a:=a-1) (b:=b-1) co (by omega)
    (by omega) (by omega) (by omega)
  exact ⟨u,f,v,h,by omega⟩

def Enlace (r s k h : ℕ) (R : ℕ → ℕ → Prop) :=
  ∃ u<2^k, ∃ v<3^h, ∀ n, R (P r (u+2^k*n)) (P s (v+3^h*n))

theorem compone {R S U : ℕ → ℕ → Prop}
    (l : Enlace r s k h R) (e : Enlace s f d w S)
    (t : ∀ x i z, R x (P s i) → S (P s i) z → U x z) :
    Enlace r f (k+d) (h+w) U := by
  obtain ⟨a,u,b,v,g⟩ := l
  obtain ⟨c,m,e,p,j⟩ := e
  obtain ⟨i,y,o,z,q⟩ := rectangulo (Nat.Coprime.pow h d (by decide))
    (by positivity) (by positivity) v m
  refine ⟨a+2^k*i,?_,e+3^w*o,?_,?_⟩
  · rw [pow_add]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ y)
    rw [Nat.mul_succ];omega
  · rw [add_comm h,pow_add]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ z)
    rw [Nat.mul_succ];omega
  intro n
  have g1 := g (i+2^d*n)
  have g2 := j (o+3^h*n)
  have eq : b+3^h*(i+2^d*n)=c+2^d*(o+3^h*n) := by
    rw [mul_add,←add_assoc,q,mul_add,←add_assoc,mul_left_comm (3^h)]
  rw [eq] at g1
  rw [show a+2^k*i+2^(k+d)*n=a+2^k*(i+2^d*n) by rw [pow_add];ring,
    show e+3^w*o+3^(h+w)*n=e+3^w*(o+3^h*n) by rw [pow_add];ring]
  exact t _ _ _ g1 g2

end CodexBAjusteEnlace
#print axioms CodexBAjusteEnlace.rectangulo_pos
#print axioms CodexBAjusteEnlace.compone
