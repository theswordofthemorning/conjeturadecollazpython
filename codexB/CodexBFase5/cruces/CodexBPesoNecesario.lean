import CodexBSumasDeImpares
import CodexBRelojOptimo

/- Codex B · El residuo con d unos iniciales exige peso mayor que d.
   Además, sus K-d posiciones restantes deben producir mediante sus
   sumas todos los residuos ajenos a los múltiplos de tres. -/
namespace CodexBPesoNecesario
open Salidas (T iterar sumar)
open Reinicios (alzar peso)
open CodexBImagenExacta (imagen destinos)
open CodexBSemillaDeProgresion (B C)
open CodexBSumasDeImpares (Forma Cubre formula)
attribute [local irreducible] T iterar peso
variable {K M d h q N r t a L z x : ℕ}
set_option maxHeartbeats 1500000

def Pleno (M K N : ℕ) := ∀ a<M, imagen a M N K=destinos
def Estable (M K : ℕ) := ∃ N₀, ∀ N≥N₀, Pleno M K N

theorem corta (m : x%B d h q=a) (u : peso (d+L) x=K) (f : iterar (d+L) x=z) :
    peso d a≤K ∧ ∃ A, Forma (K-peso d a) A ∧
      3^(K-peso d a)*iterar d a+A ≡ 2^L*z [MOD C K h q] := by
  let n := x/B d h q
  have e : x=a+2^d*((3^h*q)*n) := by
    rw [←mul_assoc,←m];exact (Nat.mod_add_div x _).symm
  have b : peso d x=peso d a := by rw [e,(alzar _ _ _).2]
  have v : iterar d x = iterar d a+3^(peso d a+h)*q*n := by
    rw [e,(alzar _ _ _).1,pow_add];ring
  rw [Cota.sumaPeso,b] at u
  have p : peso d a≤K := by omega
  have c : peso L (iterar d x)=K-peso d a := by omega
  obtain ⟨A,r,g⟩ := formula L (iterar d x)
  rw [c] at r
  rw [c,←sumar,f,v] at g
  have y : 3^(K-peso d a)*3^(peso d a+h)=3^(K+h) := by
    rw [←pow_add,show K-peso d a+(peso d a+h)=K+h by omega]
  refine ⟨p,A,r,?_⟩
  rw [←g,show 3^(K-peso d a)*(iterar d a+3^(peso d a+h)*q*n)+A=
      3^(K-peso d a)*iterar d a+A+C K h q*n by
    unfold C;rw [←y];ring]
  exact (show _ ≡ _ [MOD C K h q] from Nat.add_mul_mod_self_left _ _ _).symm

theorem fuerza (e : Pleno (B d h q) K (d+L)) (l : 0<q)
    (u : z%3≠0) :
    d≤K ∧ ∃ A, Forma (K-d) A ∧
      3^(K-d)*iterar d (2^d-1)+A ≡ 2^L*z [MOD C K h q] := by
  have a : 2^d-1<B d h q := by
    have t := Nat.le_mul_of_pos_right (2^d) (by positivity : 0<3^h*q)
    have : 0<2^d := by positivity
    unfold B;omega
  have g : z∈imagen (2^d-1) (B d h q) (d+L) K := by rw [e _ a];exact u
  obtain ⟨x,_,b,h,f⟩ := g
  have v := corta b h f
  rwa [CodexBRelojOptimo.unos] at v

theorem tres (p : 0<K) (h q : ℕ) : 3∣C K h q :=
  dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : K+h≠0)) _

theorem minimo (e : Pleno (B d h q) K (d+L)) (l : 0<q) (p : 0<K) :
    d<K := by
  obtain ⟨m,A,t,f⟩ := fuerza e l (by decide : 1%3≠0)
  obtain ⟨_,B,v,g⟩ := fuerza e l (by decide : 2%3≠0)
  by_contra! r
  have b : K-d=0 := by omega
  rw [b] at t v
  have c : A=B := by cases t;cases v;rfl
  rw [c] at f
  have a : 1 ≡ 2 [MOD 3] := Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_right L)) ((f.symm.trans g).of_dvd (tres p _ _))
  exact absurd a (by decide)

theorem necesita (e : Pleno (B d h q) K (d+L))
    (l : 0<q) (o : Nat.Coprime 2 q) (p : 0<K) : Cubre (K-d) (C K h q) := by
  have k := minimo e l p
  intro z u
  let a := 3^(K-d)*iterar d (2^d-1)
  have m : Nat.Coprime 2 (C K h q) :=
    ((by decide : Nat.Coprime 2 3).pow_right _).mul_right o
  obtain ⟨x,_,g⟩ := CodexBDosOrdenesUnPeso.fija (by unfold C;positivity)
    (m.pow_left L) 0 (a+z)
  rw [add_zero] at g
  have t : x%3≠0 := by
    have w := g.of_dvd (tres p h q)
    have v : 3∣a := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : K-d≠0)) _
    obtain ⟨r,c⟩ := v
    rw [c,Nat.ModEq,Nat.mul_add_mod] at w
    intro b
    rw [Nat.mul_mod,b,mul_zero,Nat.zero_mod] at w
    exact u w.symm
  obtain ⟨_,A,f,r⟩ := fuerza e l t
  exact ⟨A,f,Nat.ModEq.add_left_cancel' a (r.trans g)⟩

end CodexBPesoNecesario
#print axioms CodexBPesoNecesario.corta
#print axioms CodexBPesoNecesario.fuerza
#print axioms CodexBPesoNecesario.tres
#print axioms CodexBPesoNecesario.minimo
#print axioms CodexBPesoNecesario.necesita
