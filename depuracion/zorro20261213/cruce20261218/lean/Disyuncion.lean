import RadioCreciente
import AlturasAfines

/-! En la fecha de cada entero, las dos familias de todo el abanico
  creciente se distinguen por sus pendientes y por sus alturas. -/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}
variable {b J e h : ℕ}
open Auditoria Franja

def distancia (m u : ℕ) :=
  let l := plazo m u
  dos (formas l) l u ∧ ∀ p ∈ formas l, ∀ q ∈ formas l,
    juntas l u p q ∨ Lejanas (frontera l) l u p q

theorem suma_cerca {m : ℕ} (hm : 0<m) :
    Summable (costeQ (fun u => let k := plazo m u
      visita (frontera k) ((formas k).image (walk k u)))) := by
  refine transferencia (B:=fun k u => visita (frontera k) ((formas k).image (walk k u)))
    (g:=fun k => marcaLista (frontera k) (formas k) k) ?_ ?_ ?_ serie_radio hm
  · intro k n j
    unfold marcaLista
    rw [show walk k (2^k*n+j)=walk k j by exact funext (periodo k j n)]
  · intro k y
    unfold marcaLista
    split <;> norm_num
  · intro k y h
    rw [marcaLista,ite_eq_left h]

theorem tam_limite (hk : 0<k) : tam k ≤ k :=
  (Nat.pow_le_pow_right (by decide) (show escala k ≤ 10000*escala k by omega)).trans
    (inferior k hk)

theorem cabe_forma {u : ℕ} (hk : 2^k≤u) (hp : p ∈ formas k) : p.2 ≤ u := by
  have hv := (miembro.mp hp).2
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    simp [tam,escala] at hv hk
    omega
  exact hv.le.trans ((Nat.pow_le_pow_right (by decide) (tam_limite h)).trans hk)

theorem creciente_fuerte {m : ℕ} (hm : 0<m) :
    Summable (costeQ (fun u => ¬distancia m u)) := by
  refine suma_subconjunto ?_ (Fibras.serie_union (finito 1)
    (Fibras.serie_union (creciente hm) (suma_cerca hm)))
  intro u hu
  by_cases ht : u<1
  · exact .inl ht
  right
  by_cases hd : Dos m u
  · right
    by_contra hn
    refine hu ⟨hd,fun p hp q hq => ?_⟩
    by_cases he : juntas (plazo m u) u p q
    · exact .inl he
    have hk := cabe (by omega : 0<u) m
    exact .inr (separa hk (cabe_forma hk hp) (cabe_forma hk hq) (lt_of_not_ge fun h =>
      hn ⟨_,mem_image_of_mem _ hp,_,mem_image_of_mem _ hq,he,h⟩))
  exact .inl hd

set_option exponentiation.threshold 3000 in
theorem potencia_frontera (k : ℕ) :
    (frontera k)^10000 ≤ (max k 1)^2499 ∧
    k^2499 < (2^2499*frontera k)^10000 := by
  have h1 : lado (escala k) ≤ max k 1 := by
    rcases Nat.eq_zero_or_pos k with he|he
    · simp [he,escala,lado]
    exact (inferior k he).trans (le_max_left ..)
  have h2 := superior k
  constructor
  · refine le_trans ?_ (Nat.pow_le_pow_left h1 2499)
    rw [frontera,radio,lado,←pow_mul,←pow_mul,show 2499*escala k*10000 =
      10000*escala k*2499 by omega]
  refine (Nat.pow_lt_pow_left h2 (by decide : (2499:ℕ)≠0)).trans_eq ?_
  rw [frontera,radio,lado,←pow_add,←pow_mul,←pow_mul,show 10000*(escala k+1)*2499 =
    (2499+2499*escala k)*10000 by omega]

end
#print axioms suma_cerca
#print axioms tam_limite
#print axioms cabe_forma
#print axioms creciente_fuerte
#print axioms potencia_frontera
end Listas
