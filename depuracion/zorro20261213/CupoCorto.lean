/- Recuperar el sitio con ocho bits menos. El recuento debe conservar
   el exponente bajo o alto, el resto módulo 81 y las paridades. -/
import EnlaceCortes
namespace Franjas.Enlace
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral Cuenta Estrecha
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 290000

def CupoCorto (n r L N : Nat) :=
  ∃ f : Nat → Nat, (∀ j≤N, f j<N) ∧
    ∀ j k, j<k → k≤N → f j=f k →
      (∃ b, (b=3^14 ∨ b=3^15) ∧ Marca n (fecha j) b ∧ Marca n (fecha k) b) ∧
      iterar (fecha j) r%81=iterar (fecha k) r%81 ∧
      Coincide L (iterar (fecha j) r) (iterar (fecha k) r)

theorem repite {n H i L N : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (a : i≤H) (t : limite N L ≤ i)
    (alto : n%2^i ≤ 1024*2^(L+8)) (bajo : 10000000*(21+25781*N) ≤ n%2^i)
    (c : CupoCorto n (n%2^i) L N) :
    ∃ q≤i, q+1≤limite N L ∧ ∃ p, Brecha (n%2^i) q p := by
  unfold limite at *
  have hr : 0<n%2^i := by omega
  have guarda (j b : Nat) (hj : j≤N) (e : Marca n (fecha j) b) :
      En (n%2^i) b (iterar (fecha j) (n%2^i)) := by
    have tj := Estrecha.antes hj
    have w := (levantarHasta (n:=n) (i:=i) (j:=fecha j) (by omega)).2
    unfold Marca at e
    rw [w] at e
    exact ubicar hr (fun k v => suelo hn (by omega) (l.1 _ (by omega)).1)
      (by omega) e.1 e.2
  obtain ⟨f,hf,h⟩ := c
  apply Classical.byContradiction
  intro no
  apply Nat.not_succ_le_self N
  apply palomar f (fun j hj => hf j (by omega))
  intro j k jk kn rep
  obtain ⟨⟨b,hb,u,v⟩,s,w⟩ := h j k jk (by omega) rep
  have z := reconocer alto hb (guarda j b (by omega) u) (guarda k b (by omega) v) s w
  have o := orden jk
  have p := Estrecha.antes (show k≤N by omega)
  let x := iterar (fecha j) (n%2^i)
  have reg : iterar (fecha k-fecha j) x = x := by
    unfold x
    rw [Cuarta.sumar,show fecha j+(fecha k-fecha j)=fecha k by omega,z]
  have piso : ∀ d≤fecha k-fecha j, n%2^i ≤ iterar d x := by
    intro d hd
    unfold x
    rw [Cuarta.sumar]
    exact suelo hn (by omega) (l.1 _ (by omega)).1
  exact no ⟨fecha k-fecha j,by omega,by omega,vuelta hr (by omega) piso reg⟩

theorem obtener {n H i L N : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (a : i≤H) (e : Primera n i) (sin : ¬Afin n i 1)
    (alto : n%2^i ≤ 1024*2^(L+8)) (bajo : 10000000*(21+25781*N) ≤ n%2^i)
    (c : limite N L ≤ i → CupoCorto n (n%2^i) L N) :
    ∃ q≤i, q+1≤limite N L ∧ ∃ p, Brecha (n%2^i) q p := by
  by_cases t : limite N L ≤ i
  · exact repite hn l a t alto bajo (c t)
  have := (Umbral.datos hn l a e).1
  exact ⟨i-1,by omega,by omega,_,necesaria hn l a e sin⟩


theorem sitioCorto {L N r : Nat} (u : 512≤L)
    (c : limite N L ≤ 2^(L/3)) (b : 512*2^(L+8)<r) :
    10000000*(21+25781*N) ≤ r := by
  have a := Nat.pow_le_pow_right (by decide : 0<2) (by omega : L/3+24≤L+8)
  rw [Nat.pow_add 2 (L/3)] at a
  unfold limite at c
  omega

theorem nuevoMinimo {q L : Nat} (a : 2^65536<q)
    (h : q+1≤2^(23716*L/100000+32)) : 276214≤L+8 := by
  have v : 65536<23716*L/100000+32 := Nat.lt_of_not_ge fun c =>
    Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) c) (by omega)
  omega

theorem antesDeUno {n H i L : Nat} {Q : Nat → Nat}
    (hn : 0<n) (l : Llega n n (n+1) 0 0 H) (a : i≤H)
    (e : Primera n i) (sin : ¬Afin n i 1) (ini : 512≤L)
    (al : n%2^i≤1024*2^(L+8)) (ba : 512*2^(L+8)<n%2^i)
    (num : Certificado 23716 17 65 2 3 Q)
    (cap : limite (Q L) L ≤ i → CupoCorto n (n%2^i) L (Q L))
    (sep : Separa) :
    276214≤L+8 ∧ 2^276223<n%2^i ∧
    ∃ q≤i, 2^65536<q ∧ (q+1)^100000≤(2^(L+8))^23727 ∧
      q+1≤Frecuencia.tramo 2373 (L+8) ∧ ∃ p, Brecha (n%2^i) q p := by
  have tope : limite (Q L) L≤2^(23716*L/100000+32) := capacidad (by decide)
    num (by decide) (by decide) L
  have red := Nat.le_trans tope (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 23716*L/100000+32≤L/3))
  obtain ⟨q,qi,x,p,w⟩ := obtener hn l a e sin al (sitioCorto ini red ba) cap
  have z := Nat.le_trans (Nat.le_trans x red) (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : L/3≤(L+8)/3))
  have d := excluye (by omega : 512≤L+8) ba w z (sep q p w.1 w.2.1)
  have c := Nat.le_trans x tope
  have m := nuevoMinimo d c
  have r : 2^276223≤512*2^(L+8) := by
    rw [show 512=2^9 by decide, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨m, Nat.lt_of_le_of_lt r ba, q, qi, d, ?_, ?_, p, w⟩
  · apply Nat.le_trans (Nat.pow_le_pow_left c 100000)
    rw [←Nat.pow_mul, ←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_trans c (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

theorem antesDeCuatro {L : Nat} {Q : Nat → Nat}
    (h : 276214≤L+8) (num : Certificado 10473 21 92 1 3 Q) :
    (limite (Q L) L)^100000 ≤ (2^(L+8))^10486 := by
  have c := capacidad (by decide) num (by decide) (by decide) L
  apply Nat.le_trans (Nat.pow_le_pow_left c 100000)
  rw [←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def alcanza (L : Nat) := 23716*(L-8)/100000+32≤2372*L/10000

theorem ultimoBorde :
    ¬alcanza 752344 ∧
    (List.range 223).all (fun i => decide (23716*(752345+i-8)/100000+32≤2372*(752345+i)/10000)) := by
  unfold alcanza
  decide +kernel

theorem desde {L : Nat} (a : 752345≤L) : alcanza L := by
  by_cases h : 752568≤L
  · unfold alcanza; omega
  have t := of_decide_eq_true (List.all_eq_true.mp ultimoBorde.2 (L-752345)
    (List.mem_range.mpr (by omega)))
  rw [Nat.add_sub_of_le a] at t
  exact t

theorem razon2372 {V P D : Nat}
    (a : 15*D<10000*P) (b : 10000*P<95*D)
    (c : 20000*P+51*D<10000*V) (d : 10000*V<30000*P+154*D) :
    15*V<199*P ∧ 241*P<95*V := by omega

#print axioms ultimoBorde
#print axioms desde
#print axioms razon2372
#print axioms repite
#print axioms obtener
#print axioms sitioCorto
#print axioms nuevoMinimo
#print axioms antesDeUno
#print axioms antesDeCuatro
end Franjas.Enlace
