import CodexBTestigosEnRacha
import CodexBReduccionClasica

/- Codex B · Para cada padre y plazo hay una subfamilia, elegida
   sin conocer la lista de posibles socios. En su cola se descarta
   toda lista finita de rectas enteras, con las fechas libres. -/
namespace CodexBListaDeSocios
open Salidas Reinicios CodexBPendientesImpares CodexBFormaReducida
open CodexBReduccionClasica CodexBTestigosEnRacha Filter
variable {r D u y B : ℕ}

def padre (r t : ℕ) := r+589824*t
def socio (p : ℕ × ℕ) (t : ℕ) := p.1+p.2*t
def sirve (r D t : ℕ) (p : ℕ × ℕ) :=
  socio p t<padre r t ∧ Cita D (padre r t) (socio p t)

theorem pendientes (g : ∃ᶠ n:ℕ in atTop,
    y+B*(u+2^(2+D)*n)<padre r (u+2^(2+D)*n)) : B≤589824 := by
  obtain ⟨n,l,h⟩ := frequently_atTop.mp g r
  have s := Nat.le_mul_of_pos_left n (Nat.two_pow_pos (2+D))
  by_contra! v
  have t := Nat.mul_le_mul_right (u+2^(2+D)*n) (show 589824+1≤B from v)
  rw [add_mul,one_mul] at t
  unfold padre at h
  omega

theorem fijo (g : ∀ n,
    let x := padre r (u+2^(2+D)*n)
    x%589824∈QuinceMenos.pendientes ∧ 2^(2+D)∣iterar 16 x+1)
    (p : ℕ × ℕ) : ∀ᶠ n:ℕ in atTop, ¬sirve r D (u+2^(2+D)*n) p := by
  obtain ⟨y,B⟩ := p
  by_contra h
  have h : ∃ᶠ n:ℕ in atTop, sirve r D (u+2^(2+D)*n) (y,B) := h
  have l := pendientes (B:=B) (y:=y) (u:=u) (r:=r) (D:=D) (h.mono fun _ v=>v.1)
  obtain ⟨N,_,o,_⟩ := frequently_atTop.mp h 0
  let x := padre r (u+2^(2+D)*N)
  let z := y+B*(u+2^(2+D)*N)
  change z<x at o
  have e : 589824*2^(2+D)=9*2^(18+D) := by rw [pow_add,pow_add 2 18];ring
  have a (n : ℕ) : padre r (u+2^(2+D)*(N+n))=x+589824*2^(2+D)*n := by
    unfold x padre;ring
  have b (n : ℕ) : socio (y,B) (u+2^(2+D)*(N+n))=z+B*2^(2+D)*n := by
    simp only [socio,z];ring
  have f : ∃ᶠ n:ℕ in atTop, Cita D (x+589824*2^(2+D)*n) (z+B*2^(2+D)*n) := by
    rw [frequently_atTop]
    intro n
    obtain ⟨k,l,t⟩ := frequently_atTop.mp h (N+n)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show N≤k by omega)
    exact ⟨m,by omega,by rw [←a,←b];exact t.2⟩
  obtain ⟨p,c⟩ := muchas (by omega) f
  rw [e] at c
  obtain ⟨g1,g2⟩ := g N
  refine sin_recta g1 g2 (by positivity) (fun n=>?_) c
  rw [←e]
  exact Nat.add_lt_add_of_lt_of_le o (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l))

theorem finita (a : r∈QuinceMenos.pendientes) (D : ℕ) :
    ∃ u, u<2^(2+D) ∧ ∀ S : Finset (ℕ × ℕ),
      ∀ᶠ n:ℕ in atTop, ∀ p∈S, ¬sirve r D (u+2^(2+D)*n) p := by
  obtain ⟨u,v,g⟩ := elige a D
  exact ⟨u,v,fun S=> (eventually_all_finite S.finite_toSet).mpr (fun p _=>fijo g p)⟩

theorem clasico (a : r∈QuinceMenos.pendientes) (D : ℕ) :
    ∃ u, u<2^(3+D) ∧ ∀ S : Finset (ℕ × ℕ), ∃ N, ∀ n≥N, ∀ p∈S,
      let t := u+2^(3+D)*n
      socio p t<padre r t → ¬Reune D (padre r t) (socio p t) := by
  obtain ⟨u,v,g⟩ := finita a (D+1)
  rw [show 2+(D+1)=3+D by omega] at v g
  refine ⟨u,v,fun S=>?_⟩
  obtain ⟨N,f⟩ := eventually_atTop.mp (g S)
  exact ⟨N,fun n l p s t h=>f n l p s ⟨t,recorta h⟩⟩

end CodexBListaDeSocios
#print axioms CodexBListaDeSocios.pendientes
#print axioms CodexBListaDeSocios.fijo
#print axioms CodexBListaDeSocios.finita
#print axioms CodexBListaDeSocios.clasico
