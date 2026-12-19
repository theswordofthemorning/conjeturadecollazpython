import LargosDosMil
import QuinceFases

/- Las cotas certificadas se refieren a segmentos íntegros del prefijo. -/
namespace Baile.Larga
open Salidas

def Maxima (k x d : ℕ) :=
  (∃ i, i+d≤k ∧ copia d (iterar i x)) ∧ ∀ i l, i+l≤k → copia l (iterar i x) → l≤d

theorem maxima {k x d i g : ℕ} (hi : i+d≤k) (hg : g∈fases)
    (he : 2^d ∣ iterar i x + g) (hs : sin (d+1) (k-d) x=true) :
    Maxima k x d := by
  refine ⟨⟨i,hi,g,hg,he⟩,?_⟩
  rintro j l hj ⟨r,hr,hc⟩
  by_contra! h
  have hf : ∀ r ∈ fases, r ∈ Camaleonas.fases := by decide +kernel
  exact ver hs j (by omega) r (hf r hr) (dvd_trans (Nat.pow_dvd_pow 2 h) hc)

theorem maximas : Maxima 8211 a 15 ∧ Maxima 8211 b 21 :=
  ⟨maxima (by decide : 7222+15≤8211) (by decide : 41∈fases) lograA tablaA,
   maxima (by decide : 5209+21≤8211) (by decide : 5∈fases) lograB tablaB⟩

#print axioms maxima
#print axioms maximas
end Baile.Larga
