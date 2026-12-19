import CambioDoble

/-!
  Suma sobre tres partículas que leen el mismo bit. Mientras los niveles
  son estrictos, la cantidad corregida disminuye en al menos 4 en media.
  El término cuadrático es 564 veces el producto de los dos intervalos.
-/
namespace TresPistas
open Fuse Fuse.Linear Fuse.Couple Fuse.Steering

variable {p q r : Pt}

theorem cuenta (h : p.1 < q.1) :
    lenta (lugar (adv 0 p) (adv 0 q)) + lenta (lugar (adv 1 p) (adv 1 q)) + 64 ≤
      2*lenta (lugar p q) ∧
    rapida (lugar (adv 0 p) (adv 0 q)) + rapida (lugar (adv 1 p) (adv 1 q)) ≤
      2*rapida (lugar p q) + 4 := by
  obtain ⟨k,hk⟩ : ∃ k, q.1=p.1+(k+1) := ⟨q.1-p.1-1,by omega⟩
  have e : lugar p q = ⟨k+1, offset (k+1) p q⟩ := by
    simp only [lugar,show q.1-p.1=k+1 by omega]
  rw [e]
  rcases opciones hk with h1|h1
  · exact deriva cota_tabla h1
  have he := deriva cota_tabla h1
  omega

def area (p q r : Pt) :=
  3*(lenta (lugar p q)+lenta (lugar q r))+94*rapida (lugar p r)

def campo (p q : Pt) := E (gap p q) (offset (gap p q) p q)
def borde (p q : Pt) := U (gap p q) (offset (gap p q) p q)

theorem forma (h : p.1 ≤ q.1) :
    lugar p q = ⟨gap p q,offset (gap p q) p q⟩ := by
  have he : q.1-p.1=gap p q := by unfold gap Nat.dist; omega
  simp only [lugar,he]

theorem adicion (h : p.1 ≤ q.1) (i : q.1 ≤ r.1) : gap p r = gap p q + gap q r := by
  unfold gap Nat.dist
  omega

theorem producto (h : p.1 ≤ q.1) (i : q.1 ≤ r.1) :
    area p q r = 564*(gap p q:ℤ)*gap q r+3*(campo p q+campo q r)+94*borde p r := by
  have he : (gap p r:ℤ)=(gap p q:ℤ)+gap q r := by exact_mod_cast adicion h i
  simp only [area,forma h,forma i,forma (h.trans i),lenta,rapida,campo,borde,he]
  ring

theorem area_pos (h : p.1 ≤ q.1) (i : q.1 ≤ r.1) : 0 ≤ area p q r := by
  rw [producto h i]
  have a : 0 ≤ campo p q := cota_E _ _
  have b : 0 ≤ campo q r := cota_E _ _
  have c : 0 ≤ borde p r := (cota_U _ _).1
  positivity

theorem orden_estricto (h : p.1 < q.1) (i : q.1 < r.1) :
    area (adv 0 p) (adv 0 q) (adv 0 r) + area (adv 1 p) (adv 1 q) (adv 1 r) +
      8 ≤ 2*area p q r := by
  unfold area
  linarith only [(cuenta h).1,(cuenta i).1,(cuenta (h.trans i)).2]

#print axioms cuenta
#print axioms producto
#print axioms area_pos
#print axioms orden_estricto
end TresPistas
