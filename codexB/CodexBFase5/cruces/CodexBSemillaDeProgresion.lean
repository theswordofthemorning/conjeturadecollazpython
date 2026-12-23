import CodexBCualquierProgresion
import CodexBFilasDiferentes

/- Codex B · Una progresión con factor suplementario q coprimo
   con seis. El índice binario sigue permitiendo elegir la paridad.
   Se mantienen acotado el representante y exactos los dos relojes. -/
namespace CodexBSemillaDeProgresion
open Salidas (T iterar sumar)
open Reinicios (alzar peso)
attribute [local irreducible] T iterar peso
variable {a M h q d p z j e : ℕ}
set_option maxHeartbeats 1600000

def B (d h q : ℕ) := 2^d*(3^h*q)
def C (p h q : ℕ) := 3^(p+h)*q

structure Semilla (a M h q d p z : ℕ) : Prop where
  paso : M∣B d h q
  base : ∃ x, x<B d h q ∧ x%M=a ∧ iterar d x=z ∧ peso d x=p

theorem inicio (r : a<B d h q) : Semilla a (B d h q) h q d (peso d a) (iterar d a) :=
  ⟨dvd_refl _,a,r,Nat.mod_eq_of_lt r,rfl,rfl⟩

theorem cota (s : Semilla a M h q d p z) : z<C p h q := by
  obtain ⟨x,r,_,t,u⟩ := s.base
  have v := CodexBResiduoTrazo.tamano (J:=d) (b:=3^h*q) r
  rw [t,u,←mul_assoc,←pow_add] at v
  exact v

theorem replica (s : Semilla a M h q d p z) (n : ℕ) :
    ∃ x, x%M=a ∧
      iterar d x=z+C p h q*n ∧ peso d x=p ∧
      B d h q*n≤x ∧ x<B d h q*(n+1) := by
  obtain ⟨x,r,f,t,u⟩ := s.base
  refine ⟨x+B d h q*n,?_,?_,?_,
    Nat.le_add_left _ _,by rw [Nat.mul_succ];omega⟩
  · have g : x+B d h q*n ≡ x [MOD B d h q] := Nat.add_mul_mod_self_left _ _ _
    exact Eq.trans (g.of_dvd s.paso) f
  · unfold B C
    rw [mul_assoc,(alzar _ _ _).1,t,u,pow_add]
    ring
  unfold B;rw [mul_assoc,(alzar _ _ _).2,u]

theorem bit (o : Nat.Coprime 2 q) (_s : Semilla a M h q d p z) (l : e≤1) :
    ∃ n≤1, (z+C p h q*n)%2=e := by
  obtain ⟨k,f⟩ := Nat.coprime_two_left.mp (((by decide : Nat.Coprime 2 3).pow_right (p+h)).mul_right o)
  by_cases t : z%2=e
  · exact ⟨0,by decide,by simpa using t⟩
  exact ⟨1,le_rfl,by unfold C;rw [mul_one,f];omega⟩

theorem alarga (s : Semilla a M h q d p z) (l : j≤1) :
    Semilla a M h q (d+1) (p+(z+C p h q*j)%2) (T (z+C p h q*j)) := by
  obtain ⟨x,r,t,u,_,v⟩ := replica s j
  have b : B (d+1) h q=B d h q*2 := by unfold B;rw [pow_succ];ring
  refine ⟨by rw [b];exact dvd_mul_of_dvd_left s.paso 2,x,?_,r,?_,?_⟩
  · rw [b]
    exact v.trans_le (Nat.mul_le_mul_left _ (by omega))
  · rw [CodexBVisita.paso,t]
  rw [Cota.sumaPeso,peso,peso,t,u,add_zero]

theorem par (o : Nat.Coprime 2 q) (s : Semilla a M h q d p z) :
    ∃ y, Semilla a M h q (d+1) p y ∧ 2*y ≡ z [MOD q] := by
  obtain ⟨n,l,e⟩ := bit o s (by decide : 0≤1)
  have v := alarga s l
  rw [e,Nat.add_zero] at v
  refine ⟨_,v,?_⟩
  rw [T,ite_eq_left e,show 2*((z+C p h q*n)/2)=z+C p h q*n by omega,
      show C p h q*n=q*(3^(p+h)*n) by unfold C;ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem impar (o : Nat.Coprime 2 q) (s : Semilla a M h q d p z) :
    ∃ y, Semilla a M h q (d+1) (p+1) y ∧ 2*y ≡ 3*z+1 [MOD q] ∧
      (∀ k, k≤p+h → 3^k∣z+1 → 3^(k+1)∣y+1) := by
  obtain ⟨n,l,e⟩ := bit o s (by decide : 1≤1)
  have v := alarga s l
  rw [e] at v
  let y := T (z+C p h q*n)
  have f : 2*y=3*(z+C p h q*n)+1 := by unfold y;rw [T,ite_eq_right (by omega)];omega
  refine ⟨y,v,?_,?_⟩
  · rw [f,show 3*(z+C p h q*n)+1=3*z+1+q*(3*3^(p+h)*n) by unfold C;ring]
    exact Nat.add_mul_mod_self_left _ _ _
  intro k b g
  have w : 3^k∣C p h q*n := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (pow_dvd_pow 3 b) q) n
  have m := Nat.mul_dvd_mul (dvd_refl 3) (dvd_add g w)
  rw [←pow_succ',show 3*(z+1+C p h q*n)=2*(y+1) by rw [Nat.mul_succ,f];ring] at m
  exact (((by decide : Nat.Coprime 3 2).pow_left _).dvd_mul_left).mp m

end CodexBSemillaDeProgresion
#print axioms CodexBSemillaDeProgresion.inicio
#print axioms CodexBSemillaDeProgresion.cota
#print axioms CodexBSemillaDeProgresion.replica
#print axioms CodexBSemillaDeProgresion.bit
#print axioms CodexBSemillaDeProgresion.alarga
#print axioms CodexBSemillaDeProgresion.par
#print axioms CodexBSemillaDeProgresion.impar
