import ExtremoPar
import Uniformes

/- La casilla de t reúne todos los enteros obtenidos al añadir al
   parámetro un múltiplo no negativo de 2^373. Se cuenta si alguno de
   sus miembros mayor que 1 carece de socio positivo menor. -/
namespace EnlacePar
open Finset Letras Raices
open scoped Classical

noncomputable def resto (r a : ℕ) := (range (2^373)).filter fun t =>
  ∃ k, 1 < entrada r a (t+2^373*k) ∧ ¬ Precio.Baja (entrada r a (t+2^373*k))

theorem cota {a : ℕ} (ha : a%2=1) (r : ℕ) : #(resto r a) ≤ limite := by
  have e := total (n:=373) (u:=0) ha r rfl
  refine le_trans ?_ (e.le.trans (comun r))
  rw [resto,card_filter,filaTotal]
  refine sum_le_sum fun t _ => ?_
  split
  · rename_i h
    obtain ⟨k,g,b⟩ := h
    have s := (sin_socio (by omega : 0 < entrada r a (t+2^373*k))).mpr b
    obtain ⟨f,q,_⟩ := necesario g s 373
    have v := vivo g s 373
    obtain ⟨p,d⟩ := levantar r a t 373 k
    rw [d] at q
    rw [p] at v
    rw [q,valor,cuenta]
    simp [v]
  · exact Nat.zero_le _

theorem todas {a : ℕ} (ha : a%2=1) (r : ℕ) :
    1000000000000 * #(resto r a) < 499629 * 2^373 :=
  (Nat.mul_le_mul_left _ (cota ha r)).trans_lt margen

theorem padres_originales {r : ℕ} (hr : r ∈ padres) :
    #(pendientePor r 373) ≤ limite := by
  refine le_trans (card_le_card ?_) (cota (a:=9) (by decide) r)
  intro t h
  obtain ⟨u,k,hk⟩ := mem_filter.mp h
  have e : entrada r 9 (t+2^373*k) = Cota.inicio r (t+2^373*k) := by
    unfold entrada Cota.inicio
    rw [←mul_assoc,show 2^16*9=589824 by decide]
  have lo := (en_rango hr).1
  refine mem_filter.mpr ⟨u,k,?_,?_⟩
  · rw [e]
    unfold Cota.inicio
    omega
  · rwa [e]

theorem medio_por_millon {r : ℕ} (hr : r ∈ padres) :
    2000000 * #(pendientePor r 373) < 2^373 :=
  (Nat.mul_le_mul_left _ (padres_originales hr)).trans_lt medio

#print axioms cota
#print axioms todas
#print axioms padres_originales
#print axioms medio_por_millon
end EnlacePar
