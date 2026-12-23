import CodexBPalabrasPositivas

/- Codex B · La sola congruencia, con palabra de la longitud
   exigida, equivale a la pertenencia a la imagen en esa fecha. -/
namespace CodexBImagenEnUnaFecha
open Salidas (T iterar sumar)
open Reinicios (alzar peso)
open CodexBImagenExacta (imagen destinos)
open CodexBSemillaDeProgresion (B C inicio cota)
open CodexBPalabrasPositivas (Palabra formula positivo realiza)
attribute [local irreducible] T iterar peso
variable {K d h q N a r L z x y A S p : ℕ}
set_option maxHeartbeats 1800000

theorem corta (m : x%B d h q=a) (u : peso (d+L) x=K) (f : iterar (d+L) x=z) :
    peso d a≤K ∧ ∃ A, Palabra L (K-peso d a) A ∧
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

theorem reconstruye (f : a<B d h q) (k : peso d a+r=K) (v : z%3≠0)
    (t : Palabra L r S) (g : 3^r*iterar d a+S ≡ 2^L*z [MOD C K h q]) :
    z∈imagen a (B d h q) (d+L) K := by
  have w : C K h q=3^r*C (peso d a) h q := by
    unfold C;rw [←mul_assoc,←pow_add,show r+(peso d a+h)=K+h by omega]
  rw [w] at g
  have e : S ≡ 2^L*z [MOD 3^r] := by
    apply Nat.ModEq.trans _ (g.of_dvd (dvd_mul_right _ _))
    rw [add_comm];exact (show S+3^r*iterar d a ≡ S [MOD 3^r] from
      Nat.add_mul_mod_self_left _ _ _).symm
  obtain ⟨x,_,b⟩ := positivo t (by omega : 0<z) e
  have i := g
  rw [←b] at i
  have u := Nat.ModEq.mul_left_cancel' (by positivity : 3^r≠0)
    (Nat.ModEq.add_right_cancel' _ i)
  have o : iterar d a≤x :=
    (show iterar d a=x%C (peso d a) h q from
      (Nat.mod_eq_of_lt (cota (inicio f))).symm.trans u).le.trans (Nat.mod_le _ _)
  apply CodexBSuficienciaDeLasSumas.construye (inicio f) k v
    (realiza t) (by rwa [w])
  rw [←b];exact Nat.add_le_add_right (Nat.mul_le_mul_left _ o) _

theorem imagen_iff (f : a<B d h q) (k : peso d a≤K) (v : z%3≠0) (L : ℕ) :
    z∈imagen a (B d h q) (d+L) K ↔
    ∃ S, Palabra L (K-peso d a) S ∧
      3^(K-peso d a)*iterar d a+S ≡ 2^L*z [MOD C K h q] := by
  constructor
  · rintro ⟨_,_,p,r,e⟩
    exact (corta p r e).2
  rintro ⟨_,t,g⟩
  exact reconstruye f (by omega : peso d a+(K-peso d a)=K) v t g

end CodexBImagenEnUnaFecha
#print axioms CodexBImagenEnUnaFecha.corta
#print axioms CodexBImagenEnUnaFecha.reconstruye
#print axioms CodexBImagenEnUnaFecha.imagen_iff
