import CodexBSubidasPrescritas

/- Codex B · A vector (1,0) fijo, dos progresiones cualesquiera
   de los cinco padres de peso 16 permiten fijar independientemente
   las dos longitudes iniciales, si el paso de sus índices es impar. -/
namespace CodexBAscensosIndependientes
open Salidas (iterar)
open Reinicios (peso)
open CodexBPrimerAscenso (Pico)
open CodexBCartografia (anota)
open CodexBSubidasPrescritas (pico prepara pareja)
attribute [local irreducible] Salidas.T iterar peso
variable {a b q m n z s h : ℕ}
set_option maxHeartbeats 1600000

def Libre (a b M m n : ℕ) := ∃ K₀, ∀ K≥K₀, ∃ N₀, ∀ N≥N₀, ∀ z, z%3≠0 →
  ∃ x y, x ≡ a [MOD M] ∧ y ≡ b [MOD M] ∧ y<x ∧ Pico x m ∧ Pico y n ∧
    iterar (N+1) x=z ∧ iterar N y=z ∧ peso (N+1) x=K ∧ peso N y=K ∧
    anota x (N+1) y N (1,0)

theorem todos (l : 0<q) (o : Nat.Coprime 2 q) (u : 2^16∣a+1) (v : 2^16∣b+1)
    (h : 16≤m) (k : 16≤n) : Libre a b (2^16*q) m n := by
  obtain ⟨a₀,a₁,a₂⟩ := prepara h o u
  obtain ⟨b₀,b₁,b₂⟩ := prepara k o v
  let M := 2^16*q*(2^(m+1)*2^(n+1))
  have d : 2^16*q∣M := dvd_mul_right _ _
  have d₁ : 2^(m+1)∣M := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have d₂ : 2^(n+1)∣M := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨k₀,f⟩ := pareja (by unfold M;positivity : 0<M) a₀ b₀
  refine ⟨k₀,fun K c=>?_⟩
  obtain ⟨n₀,t⟩ := f K c
  refine ⟨n₀,fun N e z g=>?_⟩
  obtain ⟨x,y,p,r,j,w⟩ := t N e z g
  exact ⟨x,y,(p.of_dvd d).trans a₁,(r.of_dvd d).trans b₁,j,
    pico (by omega) (((p.of_dvd d₁).add_right 1).trans a₂),
    pico (by omega) (((r.of_dvd d₂).add_right 1).trans b₂),w⟩

theorem cinco (u : 2^16∣a+1) (v : 2^16∣b+1) (h : 16≤m) (k : 16≤n) :
    Libre a b 589824 m n :=
  todos (by decide : 0<9) (by decide) u v h k

theorem mismos (h : 16≤m) (k : 16≤n) :
    Libre 4194303 2097151 43057152 m n :=
  todos (by decide : 0<657) (by decide) (by decide) (by decide) h k

end CodexBAscensosIndependientes
#print axioms CodexBAscensosIndependientes.todos
#print axioms CodexBAscensosIndependientes.cinco
#print axioms CodexBAscensosIndependientes.mismos
