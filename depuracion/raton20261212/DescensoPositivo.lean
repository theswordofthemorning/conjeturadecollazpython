/- Certificación de caminos afines para los cocientes por potencias de tres. -/
import NucleoPositivo
import DescensoRamas

namespace NucleoPositivo
open Ramas (Afin valor ramas_paridad)

def Regla (c : Nat) :=
  ∀ n, n%2=1 → n%3≠0 → Une n (c*n+1)

def avance (d : Nat) (p q : Afin) : Bool :=
  (q.1 == 2*p.1 && q.2 == 2*p.2) ||
  (q.1 == 3*p.1 && q.2 == 3*p.2) ||
  ((p.1%6 == 0 && p.2%2 == 1 && p.2%3 != 0) &&
   (q.1 == d*p.1 && q.2 == d*p.2+1)) ||
  ((p.1%6 == 0 && p.2%2 == 1 && p.2%3 != 0) &&
    ((2*q.1 == 3*p.1 && 2*q.2 == 3*p.2+1) ||
     (q.1 == 3*p.1 && q.2 == 3*p.2+1)))

theorem sentido {d : Nat} (p q : Afin) (v : Nat)
    (h : Regla d) (hp : 0<p.2)
    (hh : avance d p q=true) : Une (valor p v) (valor q v) := by
  simp only [avance,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hh
  unfold valor
  rcases hh with ((⟨hu,hw⟩|⟨hu,hw⟩)|⟨⟨⟨hx,hy⟩,hz⟩,hu,hw⟩)|⟨⟨⟨hx,hy⟩,hz⟩,he⟩
  · rw [hu,hw,Nat.mul_assoc,← Nat.mul_add]
    exact por_dos _ (by omega)
  · rw [hu,hw,Nat.mul_assoc,← Nat.mul_add]
    exact por_tres _ (by omega)
  · rw [hu,hw,Nat.mul_assoc,← Nat.add_assoc,← Nat.mul_add]
    have hr : p.1*v%6=0 := by rw [Nat.mul_mod,hx]; simp
    exact h _ (by omega) (by omega)
  · have hr : p.1*v%6=0 := by rw [Nat.mul_mod,hx]; simp
    rcases he with ⟨hu,hw⟩|⟨hu,hw⟩
    · have hj := congrArg (fun t => t*v) hu
      simp only [Nat.mul_assoc] at hj
      rw [show q.1*v+q.2=(3*(p.1*v+p.2)+1)/2 by omega]
      exact impar _ (by omega) (by omega)
    · rw [hu,hw,Nat.mul_assoc,← Nat.add_assoc,← Nat.mul_add]
      exact impar_entero _ (by omega) (by omega)

def arista (d : Nat) (p q : Afin) : Bool :=
  (0 < p.2) && (0 < q.2) && (avance d p q || avance d q p)

theorem localmente {d : Nat} (p q : Afin) (v : Nat)
    (h : Regla d) (hh : arista d p q=true) :
    Une (valor p v) (valor q v) := by
  simp only [arista,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hh
  rcases hh with ⟨⟨hp,hq⟩,hf|hf⟩
  · exact sentido p q v h hp hf
  · exact (sentido q p v h hq hf).inv

def valido (d : Nat) (p z : Afin) : List Afin → Bool
  | [] => arista d p z
  | q::qs => arista d p q && valido d q z qs

theorem encadenar {d : Nat} (p z : Afin) (v : Nat) (qs : List Afin)
    (h : Regla d) (hh : valido d p z qs=true) :
    Une (valor p v) (valor z v) := by
  induction qs generalizing p with
  | nil => exact localmente _ _ _ h hh
  | cons q qs ih =>
    rw [valido,Bool.and_eq_true] at hh
    exact (localmente p q v h hh.1).encadena (ih _ hh.2)

def Familia (r : Nat) (a b : Nat) := ∀ v, 1<a*v+b → Regla r → Cae (a*v+b)

theorem cert {r a b : Nat} (z : Afin) (qs : List Afin)
    (hh : valido r (a,b) z qs=true)
    (hm : 0<z.2 ∧ z.1≤a ∧ (z.2<b ∨ (z.2=b ∧ b=1 ∧ z.1<a))) :
    Familia r a b := by
  intro v hv h
  refine ⟨valor z v,?_,?_,encadenar (a,b) z v qs h hh⟩
  · unfold valor
    omega
  · unfold valor
    have hl := Nat.mul_le_mul_right v hm.2.1
    rcases hm.2.2 with he|⟨he,hb,ha⟩
    · omega
    · have hp : 0<v := Nat.pos_of_ne_zero (by intro h0; rw [h0,Nat.mul_zero] at hv; omega)
      have := Nat.mul_lt_mul_of_pos_right ha hp
      omega

theorem dos {r a b : Nat} (he : Familia r (2*a) b) (ho : Familia r (2*a) (b+a)) :
    Familia r a b := by
  intro v hv h
  rcases ramas_paridad a b v with e|e
  · rw [e] at hv ⊢
    exact he _ hv h
  · rw [e] at hv ⊢
    exact ho _ hv h

theorem cubrir {r D : Nat} (hd : 0<D)
    (ht : ∀ b, 0<b → b≤D → Familia r D b) : Desciende (Regla r) := by
  intro n hn h
  let b := (n-1)%D+1
  have hu := Nat.mod_lt (n-1) hd
  have he : D*((n-1)/D)+b=n := by
    unfold b
    have := Nat.mod_add_div (n-1) D
    omega
  have hg := ht b (by unfold b; omega) (by unfold b; omega) ((n-1)/D) (by omega) h
  rwa [he] at hg


#print axioms cert
#print axioms cubrir
end NucleoPositivo
