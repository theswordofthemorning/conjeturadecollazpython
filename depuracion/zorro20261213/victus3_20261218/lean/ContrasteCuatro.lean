import DesplazaCuatro

/-! Un empate nuevo en el padre 248743. Los relojes del visitante no
tienen tope al verificar la necesidad o la ausencia de alternativas. -/
namespace ContrasteCuatro
open Salidas Reinicios FechaImpar CuatroImpares AdelantoImpar IntervaloImpar
set_option maxHeartbeats 18000000

def N (v : Nat) := 229690279+603979776*v

theorem origen (v : Nat) : N v = 248743+589824*(389+1024*v) := by unfold N; omega

def L (h : Nat) (s : Soporte) : Bool :=
  probar s 45 (peso h 229690279+4) 229690279 603979776 (iterar h 229690279)
    (3^peso h 229690279*(603979776/2^h)) 0 1

theorem ver : L 25 ⟨9,6,6⟩=true ∧ L 26 ⟨9,0,6⟩=true := by decide +kernel

theorem necesario {s : Soporte} {h : Nat} (ok : L h s=true)
    (mul : 603979776=2^h*(603979776/2^h)) {v m j : Nat}
    (m1 : m<N v) (eq : iterar j m=iterar h (N v)) (pe : peso j m≤peso h (N v)+4) :
    peso j m=peso h (N v)+4 ∧ Admitido s v := by
  have g := alzar h 229690279 (603979776/2^h*v)
  rw [← Nat.mul_assoc (2^h),← mul, ← Nat.mul_assoc (3^_)] at g
  unfold N at *
  rw [g.1] at eq
  rw [g.2] at pe ⊢
  have c := correcto s 45 (k:=peso h 229690279+4) (n:=229690279) (a:=603979776)
    (y:=iterar h 229690279) (b:=3^peso h 229690279*(603979776/2^h))
    (t:=0) (c:=1) (v:=v) ok m1 pe eq
  simpa only [Nat.one_mul,Nat.zero_add] using c

theorem anterior {v h : Nat} (r : v%9=6) : Llega (N v) h 4 := by
  obtain ⟨z,hz⟩ : ∃ z, v=6+9*z := ⟨v/9,by omega⟩
  rw [hz]
  let m := 3044795207+2^32*z
  have g : iterar 6 m=N (6+9*z) ∧ peso 6 m=4 := by
    have a := alzar 6 3044795207 (2^26*z)
    rw [show iterar 6 3044795207=3853568935 by decide +kernel,
        show peso 6 3044795207=4 by decide +kernel] at a
    simp only [← Nat.mul_assoc] at a
    have n : N (6+9*z)=3853568935+3^4*2^26*z := by unfold N; omega
    rw [n]
    exact a
  refine ⟨m,6+h,by unfold m; omega,by unfold m N; omega,?_,?_⟩
  · rw [sumar,g.1]
  rw [junta,g.1,g.2,Nat.add_comm]
  exact Nat.le_refl _

theorem nueva (z : Nat) :
    let m := 181483679+2^32*z
    0<m ∧ m<N (9*z) ∧ iterar 32 m=iterar 26 (N (9*z)) ∧
    peso 32 m=peso 26 (N (9*z))+4 ∧ 81*m=64*N (9*z)+143 := by
  let m := 181483679+2^32*z
  have x := alzar 26 229690279 (81*z)
  have y := alzar 32 181483679 z
  rw [show iterar 26 229690279=442001828 by decide +kernel,
      show peso 26 229690279=17 by decide +kernel, ← Nat.mul_assoc, ← Nat.mul_assoc] at x
  rw [show iterar 32 181483679=442001828 by decide +kernel,
      show peso 32 181483679=21 by decide +kernel] at y
  have h : N (9*z)=229690279+2^26*81*z := by unfold N; omega
  rw [h]
  exact ⟨by omega,by omega,y.1.trans x.1.symm,by rw [x.2,y.2],by omega⟩


theorem antes (v h : Nat) (hh : h≤25) : Llega (N v) h 4 ↔ v%9=6 := by
  constructor
  · rintro ⟨m,j,_,mn,e,p⟩
    obtain ⟨j',e',w⟩ := prolongar e hh
    have r := (necesario ver.1 (by decide) mn e' (by omega)).2
    exact r.elim id id
  exact anterior

theorem empate (v : Nat) :
    ¬ Llega (N v) 26 3 ∧ (Llega (N v) 26 4 ↔ v%9=0 ∨ v%9=6) := by
  constructor
  · rintro ⟨m,j,_,mn,e,p⟩
    have := (necesario ver.2 (by decide) mn e (by omega)).1
    omega
  constructor
  · rintro ⟨m,j,_,mn,e,p⟩
    exact (necesario ver.2 (by decide) mn e p).2
  rintro (r|r)
  · obtain ⟨z,rfl⟩ : ∃ z, v=9*z := ⟨v/9,by omega⟩
    obtain ⟨pos,mn,e,p,_⟩ := nueva z
    exact ⟨_,32,pos,mn,e,Nat.le_of_eq p⟩
  exact anterior r
end ContrasteCuatro
#print axioms ContrasteCuatro.nueva
#print axioms ContrasteCuatro.antes
#print axioms ContrasteCuatro.empate
