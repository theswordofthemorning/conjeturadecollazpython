import CodexBSuficienciaDeLasSumas

/- Codex B · Para poner el último impar en una vuelta exacta basta
   escoger entre una racha inicial y la misma racha retrasada un paso.
   Las dos posiciones prohibidas no pueden darse a la vez. -/
namespace CodexBDosPrefijosDeImpares
open CodexBOrdenarImpares (Realiza agrega vacia)
open CodexBVentanaTernaria (largo potencia)
variable {H r z B L : ℕ}
set_option maxHeartbeats 1400000

def unos (r : ℕ) := 3^r-2^r

theorem suma (r : ℕ) : unos r+2^r=3^r :=
  Nat.sub_add_cancel (Nat.pow_le_pow_left (by decide) _)

theorem paso (r : ℕ) : unos (r+1)=3*unos r+2^r := by
  have a := suma r
  have t := suma (r+1)
  rw [pow_succ 2,pow_succ 3] at t
  omega

theorem prefijo (r j : ℕ) : Realiza r (2^j*unos r) (j+r) := by
  induction r with
  | zero => simpa [unos] using vacia j
  | succ r h =>
    have k := agrega h le_rfl
    rw [paso,show 2^j*(3*unos r+2^r)=3*(2^j*unos r)+2^(j+r) by rw [pow_add];ring]
    exact k

theorem busca (t : z%3≠0) (b : 3∣B) (H : ℕ) :
    ∃ i<largo H, B+2^i ≡ z [MOD 3^(H+1)] := by
  obtain ⟨x,_,e⟩ := CodexBDosOrdenesUnPeso.fija (by positivity : 0<3^(H+1))
    (by simp : Nat.Coprime 1 (3^(H+1))) B z
  rw [one_mul,add_comm x B] at e
  have v := e.of_dvd (dvd_pow_self _ (by omega : H+1≠0))
  obtain ⟨n,r⟩ := b
  have u : x%3≠0 := by rw [r,Nat.ModEq,Nat.mul_add_mod] at v;omega
  obtain ⟨i,g,f⟩ := potencia u H
  exact ⟨i,g,(f.add_left B).trans e⟩

theorem disjuntas (l : r≤H) {i j : ℕ} (f : i<r) (g : j≤r) :
    ¬ 2^i ≡ 3*unos r+2^j [MOD 3^(H+1)] := by
  have a : 2^i≤unos r := by
    cases r with
    | zero => omega
    | succ r =>
      have u := Nat.pow_le_pow_right (n:=2) (by decide) (show i≤r by omega)
      rw [paso];omega
  have b := Nat.pow_le_pow_right (n:=2) (by decide) g
  have t := Nat.pow_le_pow_right (n:=3) (by decide) l
  have v := suma r
  have c : 0<2^r := by positivity
  have u : 3*unos r+2^j<3^(H+1) := by rw [pow_succ];omega
  have w : 0<2^j := by positivity
  rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 2^i<3^(H+1)),Nat.mod_eq_of_lt u]
  omega

theorem coloca (l : r≤H) (t : z%3≠0) (b : 3∣B) :
    ∃ A i, A≤2*unos r ∧ i<largo H ∧ Realiza (r+1) (3*A+2^i) (i+1) ∧
      B+(3*A+2^i) ≡ z [MOD 3^(H+1)] := by
  obtain ⟨i,u,e⟩ := busca t (dvd_add b (dvd_mul_right 3 (unos r))) H
  by_cases g : r ≤ i
  · have v : Realiza r (unos r) r := by simpa using prefijo r 0
    rw [Nat.add_assoc] at e
    exact ⟨_,_,by omega,u,agrega v g,e⟩
  obtain ⟨j,w,h⟩ := busca t (dvd_add b (dvd_mul_right 3 (2*unos r))) H
  have a : 1+r≤j := by
    by_contra! k
    apply disjuntas l (by omega : i<r) (by omega : j≤r)
    have y := e.trans h.symm
    rw [show B+3*(2*unos r)+2^j=B+3*unos r+(3*unos r+2^j) by ring] at y
    exact Nat.ModEq.add_left_cancel' _ y
  have d : Realiza r (2*unos r) (1+r) := by simpa using prefijo r 1
  rw [Nat.add_assoc] at h
  exact ⟨_,_,le_rfl,w,agrega d a,h⟩

theorem espacio (l : 0<H) (h : largo H≤L) : 6*3^(H+1)≤2^L := by
  have v (x : ℕ) (t : 3≤x) : 18*x≤2^(2*x) := by
    induction x,t using Nat.le_induction with
    | base => decide
    | succ x g ih => rw [Nat.mul_succ 2 x,pow_add];omega
  have t : 3≤3^H := by
    simpa using Nat.pow_le_pow_right (n:=3) (by decide) (show 1≤H by omega)
  have k := (v _ t).trans (Nat.pow_le_pow_right (by decide) h)
  rw [pow_succ];omega

end CodexBDosPrefijosDeImpares
#print axioms CodexBDosPrefijosDeImpares.suma
#print axioms CodexBDosPrefijosDeImpares.paso
#print axioms CodexBDosPrefijosDeImpares.prefijo
#print axioms CodexBDosPrefijosDeImpares.busca
#print axioms CodexBDosPrefijosDeImpares.disjuntas
#print axioms CodexBDosPrefijosDeImpares.coloca
#print axioms CodexBDosPrefijosDeImpares.espacio
