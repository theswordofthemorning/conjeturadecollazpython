import CodexBInversaHoja

/- Codex B · Treinta y ocho progresiones de destinos que admiten
   una llegada desde las hojas en exactamente trece pasos de T.
   El núcleo comprueba destinos, pesos y cobertura modular. -/
namespace CodexBTablaTrece
open Salidas Reinicios CodexBHojaV

def tabla : List (ℕ × ℕ × ℕ) :=
  [(1,909,2),(2,1365,2),(5,4437,2),(7,6357,2),(8,7281,2),
   (10,9045,2),(11,10005,2),(13,11829,2),(14,12741,2),(22,19797,2),
   (25,22755,2),(26,23637,2),(4,1137,3),(16,4821,3),(19,5763,3),
   (20,5973,3),(23,6933,3),(43,13041,3),(44,13347,3),(47,14259,3),
   (58,17589,3),(70,21219,3),(71,21525,3),(73,22101,3),(74,22449,3),
   (77,23361,3),(17,1713,4),(31,3093,4),(46,4629,4),(50,5043,4),
   (98,9813,4),(112,11325,4),(127,12843,4),(131,13233,4),(179,18099,4),
   (193,19491,4),(208,21027,4),(212,21429,4)]

def correcta (p : ℕ × ℕ × ℕ) :=
  decide (Hoja p.2.1 ∧ iterar 13 p.2.1=p.1 ∧ peso 13 p.2.1=p.2.2 ∧
    2≤p.2.2 ∧ p.2.2≤4 ∧ 9*p.2.1<8192*p.1)

def alcanza (r : ℕ) (p : ℕ × ℕ × ℕ) := decide (r%3^(p.2.2+1)=p.1)

theorem control : tabla.all correcta=true := by decide +kernel

theorem completa : ∀ r<243, r%3≠0 → tabla.any (alcanza r)=true := by
  decide +kernel

theorem dato (y : ℕ) (h : y%3≠0) : ∃ a q w,
    Hoja q ∧ iterar 13 q=a ∧ peso 13 q=w ∧ 2≤w ∧ w≤4 ∧
    9*q<8192*a ∧ y%3^(w+1)=a := by
  obtain ⟨⟨a,q,w⟩,t,e⟩ := List.any_eq_true.mp
    (completa (y%243) (by omega) (by omega))
  have b := List.all_eq_true.mp control _ t
  simp only [correcta,decide_eq_true_eq] at b
  simp only [alcanza,decide_eq_true_eq] at e
  obtain ⟨p,d,u,l,r,g⟩ := b
  have k : 3^(w+1) ∣ 243 := Nat.pow_dvd_pow 3 (show w+1≤5 by omega)
  rw [Nat.mod_mod_of_dvd y k] at e
  exact ⟨a,q,w,p,d,u,l,r,g,e⟩

end CodexBTablaTrece

#print axioms CodexBTablaTrece.control
#print axioms CodexBTablaTrece.completa
#print axioms CodexBTablaTrece.dato

