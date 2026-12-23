import CodexBCotasDesdeLaCima

/- Codex B · Cancelación de las dos partes pequeñas. La cota se
   expresa en las coordenadas observadas de la V, sin límite global. -/
namespace CodexBCancelarDosCimas
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBCotasDesdeLaCima (Raiz constantes)
attribute [local irreducible] Salidas.T iterar peso
variable {m n x y a b i j L A B C D P Q z h : ℕ}
set_option maxHeartbeats 2000000

theorem partes (r : Raiz x m a) (l : 0<L) (p : i≤L) :
    ∃ A B, 2^L*iterar (m+i) x+B=2^(L-i)*(3^peso (m+i) x*a)+A ∧
        3*(A+2^L)≤2*3^L ∧ 3*B<3^L+3*2^L := by
  have e := ImparesSocio.racha r.datos
  have u : iterar m x%2=0 := by
    have f : (3^m*a)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod];simp [r.impar]
    omega
  have v := (CodexBImpulsoDelUltimo.racha ⟨_,r.datos⟩ le_rfl).2
  obtain ⟨A,g,b,c⟩ := constantes u l p
  refine ⟨A,_,?_,b,c⟩
  rw [sumar,Cota.sumaPeso,v,pow_add 3,g]
  calc
    _=2^(L-i)*3^peso i (iterar m x)*(iterar m x+1)+A := by ring
    _=_ := by rw [e];ring

theorem cancela (a : z+B=P+A) (b : z+D=Q+C) (p : h∣P) (q : h∣Q)
    (u : A+D<h) (v : C+B<h) : P=Q := by
  have m : P+(A+D)=Q+(C+B) := by omega
  have l := congrArg (fun x=>x%h) m
  simp only [Nat.add_mod P,Nat.add_mod Q,Nat.mod_eq_zero_of_dvd p,Nat.mod_eq_zero_of_dvd q,
    zero_add,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v] at l
  omega

theorem principales (r : Raiz x m a) (s : Raiz y n b)
    (t : 0<L) (p : i≤L) (q : j≤L)
    (u : L≤peso (m+i) x) (v : L≤peso (n+j) y)
    (e : iterar (m+i) x = iterar (n+j) y) :
    2^(L-i)*(3^peso (m+i) x*a)=2^(L-j)*(3^peso (n+j) y*b) := by
  obtain ⟨A,B,f,f₁,f₂⟩ := partes r t p
  obtain ⟨C,D,g,g₁,g₂⟩ := partes s t q
  rw [e] at f
  exact cancela f g
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 u) _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 v) _) _)
    (by omega) (by omega)

theorem orden (t : 0<h) (p : ¬h∣b) (f : h^m*a=h^n*b) : m≤n := by
  by_contra! l
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show n+1≤m by omega)
  rw [e,add_assoc,pow_add,mul_assoc] at f
  have u := Nat.eq_of_mul_eq_mul_left (by positivity : 0<h^n) f
  apply p
  rw [←u]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : 1+k≠0)) _

theorem igual (t : 0<h) (p : ¬h∣a) (q : ¬h∣b) (f : h^m*a=h^n*b) :
    m=n ∧ a=b := by
  have l := le_antisymm (orden t q f) (orden t p f.symm)
  rw [l] at f
  exact ⟨l,Nat.eq_of_mul_eq_mul_left (by positivity : 0<h^n) f⟩

theorem rigidez (r : Raiz x m a) (s : Raiz y n b)
    (t : 0<L) (p : i≤L) (q : j≤L)
    (u : L≤peso (m+i) x) (v : L≤peso (n+j) y)
    (e : iterar (m+i) x = iterar (n+j) y) :
    i=j ∧ peso (m+i) x=peso (n+j) y ∧ a=b := by
  have f := principales r s t p q u v e
  have h (k d : ℕ) (o : d%2=1) : ¬2∣3^k*d := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,Nat.pow_mod];simp [o]
  obtain ⟨w,c⟩ := igual (by decide : 0<2) (h _ _ r.impar) (h _ _ s.impar) f
  exact ⟨by omega,igual (by decide : 0<3)
    (mt Nat.mod_eq_zero_of_dvd r.tres) (mt Nat.mod_eq_zero_of_dvd s.tres) c⟩

end CodexBCancelarDosCimas
#print axioms CodexBCancelarDosCimas.partes
#print axioms CodexBCancelarDosCimas.cancela
#print axioms CodexBCancelarDosCimas.principales
#print axioms CodexBCancelarDosCimas.orden
#print axioms CodexBCancelarDosCimas.igual
#print axioms CodexBCancelarDosCimas.rigidez
