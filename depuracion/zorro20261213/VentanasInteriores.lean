/- Recortar 64 fechas a ambos lados de la ventana. Se reservan dos
   colores para los extremos de la lista de muestras. -/
import CupoCorto
namespace Franjas.Interiores
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral Cuenta Estrecha Enlace
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1000000

theorem elegir {j p : Nat} (m : Estrecha.Dentro j p) :
    Estrecha.Dentro (j+125743) (p+79335) ∨
      (270000*3^p < 270001*2^j ∧ Estrecha.Dentro (j+126797) (p+80000)) := by
  by_cases t : 2^(j+125743) ≤ 3^(p+79335)
  · left
    refine ⟨t,?_⟩
    rw [Nat.pow_add 3 p,Nat.pow_add 2 j,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt m.2))
      (Nat.mul_lt_mul_of_pos_left (by decide +kernel : 3^79335 < 2^125743)
        (by have := Nat.two_pow_pos j; omega))
  right
  refine ⟨?_, (particion m).resolve_left fun a => t a.1⟩
  rw [Nat.pow_add 3 p,Nat.pow_add 2 j] at t
  have a := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge t) (by decide : 0<270000)
  have b := Nat.mul_lt_mul_of_pos_left
    (by decide +kernel : 270000*2^125743 < 270001*3^79335) (Nat.two_pow_pos j)
  rw [Nat.mul_left_comm (2^j) 270000,Nat.mul_left_comm (2^j) 270001] at b
  have c := Nat.lt_trans a b
  rw [←Nat.mul_assoc,←Nat.mul_assoc 270001] at c
  exact Nat.lt_of_mul_lt_mul_right c

theorem reserva {j N L i : Nat} (a : 0<j) (b : j≤N+1)
    (t : limite (N+2) L ≤ i) : 21+64≤Estrecha.fecha j ∧ Estrecha.fecha j+L+64<i := by
  have m := Estrecha.antes b
  have l : 21+64≤Estrecha.fecha 1 := by
    decide +kernel
  have v : Estrecha.fecha 1 ≤ Estrecha.fecha j := by
    rcases Nat.eq_or_lt_of_le (show 1≤j by omega) with e|g
    · exact Nat.le_of_eq (congrArg Estrecha.fecha e)
    exact Nat.le_of_lt (orden g)
  unfold limite at t
  omega

def Interiores (n r L N : Nat) :=
  ∃ f : Nat → Nat, (∀ j, 0<j → j≤N+1 → f j<N) ∧
    ∀ j k, 0<j → j<k → k≤N+1 → f j=f k →
      (∃ b, (b=3^14 ∨ b=3^15) ∧ Enlace.Marca n (Estrecha.fecha j) b ∧ Enlace.Marca n (Estrecha.fecha k) b) ∧
      iterar (Estrecha.fecha j) r%81=iterar (Estrecha.fecha k) r%81 ∧
      Coincide L (iterar (Estrecha.fecha j) r) (iterar (Estrecha.fecha k) r)

theorem completar {n r L N : Nat} (h : Interiores n r L N) :
    CupoCorto n r L (N+2) := by
  obtain ⟨f,a,b⟩ := h
  refine ⟨fun j => if j=0 then N else if j=N+2 then N+1 else f j, ?_, ?_⟩
  · intro j u
    have := a j
    dsimp only
    split <;> try split
    all_goals omega
  intro j k l u v
  have x := a j
  have y := a k
  dsimp only at v
  split at v <;> split at v <;> try split at v
  all_goals try omega
  all_goals try split at v
  all_goals try omega
  all_goals exact b j k (by omega) l (by omega) v

theorem capacidadInterior {r d h a b L : Nat} {Q : Nat → Nat}
    (p : 0<a+b) (k : Certificado r d h a b Q)
    (u : 10000≤r) (v : 13≤d) (l : 512≤L) :
    limite (Q L+2) L ≤ 2^(r*L/100000+d+15) := by
  have f := extender p k L
  let s := r*L/100000
  have g := Nat.mul_le_mul_right L u
  have x : s<2^s := Nat.lt_two_pow_self
  have y : 2^(s+13)≤techo r d L :=
    Nat.pow_le_pow_right (by decide) (by unfold s; omega)
  rw [Nat.pow_add,show 2^13=8192 by decide] at y
  have w : L+51584 ≤ techo r d L := by unfold s at x y; omega
  rw [Nat.pow_add _ _ 15,show 2^15=32768 by decide]
  change 25781*(Q L+2)+L+22≤techo r d L*32768
  omega

theorem nuevoMinimo {q L : Nat} (a : 2^65536<q)
    (h : q+1≤2^(23715*L/100000+28)) : 276243≤L+8 := by
  have v : 65536<23715*L/100000+28 := Nat.lt_of_not_ge fun c =>
    Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) c) (by omega)
  omega

theorem antesDeUno {n H i L : Nat} {Q : Nat → Nat}
    (hn : 0<n) (l : Llega n n (n+1) 0 0 H) (a : i≤H)
    (e : Primera n i) (sin : ¬Afin n i 1) (ini : 512≤L)
    (al : n%2^i≤1024*2^(L+8)) (ba : 512*2^(L+8)<n%2^i)
    (num : Certificado 23715 13 103 83 17 Q)
    (cap : limite (Q L+2) L ≤ i → Interiores n (n%2^i) L (Q L))
    (sep : Separa) :
    276243≤L+8 ∧ 2^276252<n%2^i ∧
    ∃ q≤i, 2^65536<q ∧ (q+1)^1000000≤(2^(L+8))^237245 ∧
      q+1≤Frecuencia.tramo 2373 (L+8) ∧ ∃ p, Brecha (n%2^i) q p := by
  have tope : limite (Q L+2) L≤2^(23715*L/100000+28) := capacidadInterior (by decide)
    num (by decide) (by decide) ini
  have red := Nat.le_trans tope (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 23715*L/100000+28≤L/3))
  obtain ⟨q,qi,x,p,w⟩ := obtener hn l a e sin al (sitioCorto ini red ba) (fun t => completar (cap t))
  have z := Nat.le_trans (Nat.le_trans x red) (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : L/3≤(L+8)/3))
  have d := excluye (by omega : 512≤L+8) ba w z (sep q p w.1 w.2.1)
  have c := Nat.le_trans x tope
  have m := nuevoMinimo d c
  have r : 2^276252≤512*2^(L+8) := by
    rw [show 512=2^9 by decide, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨m, Nat.lt_of_le_of_lt r ba, q, qi, d, ?_, ?_, p, w⟩
  · apply Nat.le_trans (Nat.pow_le_pow_left c 1000000)
    rw [←Nat.pow_mul, ←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_trans c (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

theorem antesDeCuatro {L : Nat} {Q : Nat → Nat}
    (h : 276243≤L+8) (num : Certificado 10472 14 95 15 1 Q) :
    (limite (Q L+2) L)^1000000 ≤ (2^(L+8))^104822 := by
  have c := capacidadInterior (by decide) num (by decide) (by decide) (by omega : 512≤L)
  apply Nat.le_trans (Nat.pow_le_pow_left c 1000000)
  rw [←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def alcanza (L : Nat) := 23715*(L-8)/100000+28≤2372*L/10000

theorem ultimoBorde :
    ¬alcanza 521817 ∧
    (List.range 238).all (fun i => decide (23715*(521818+i-8)/100000+28≤2372*(521818+i)/10000)) := by
  unfold alcanza
  decide +kernel

theorem desde {L : Nat} (a : 521818≤L) : alcanza L := by
  by_cases h : 522056≤L
  · unfold alcanza; omega
  have t := of_decide_eq_true (List.all_eq_true.mp ultimoBorde.2 (L-521818)
    (List.mem_range.mpr (by omega)))
  rw [Nat.add_sub_of_le a] at t
  exact t

#print axioms elegir
#print axioms reserva
#print axioms completar
#print axioms capacidadInterior
#print axioms nuevoMinimo
#print axioms antesDeUno
#print axioms antesDeCuatro
#print axioms ultimoBorde
#print axioms desde
end Franjas.Interiores
