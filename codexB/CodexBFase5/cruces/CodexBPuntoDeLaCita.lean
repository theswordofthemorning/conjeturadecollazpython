import CodexBAccesoCita

/- Codex B · La fecha propuesta sólo depende del viajero mayor.
   Transportar una coincidencia no altera las paridades anteriores. -/
namespace CodexBPuntoDeLaCita
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis CodexBComprobacionDeCita
open CodexBFormulaDeCita CodexBAccesoCita
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y u s j i k h : ℕ}

theorem separa (l : k<h) (a : (x+1)%2^(k-1)=2^(k-2))
    (b : (x+1)%2^(h-1)=2^(h-2)) : False := by
  have t := Nat.mod_mod_of_dvd (x+1) (pow_dvd_pow 2 (show k-1≤h-1 by omega))
  rw [b,a,Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (show k-1≤h-2 by omega))] at t
  exact (by positivity : (0:ℕ)<2^(k-2)).ne t

theorem unica (a : cita x k) (b : cita x h) : k=h := by
  unfold cita at a b
  rcases a with ⟨_,_⟩|⟨_,_⟩|⟨_,_,p⟩ <;>
    rcases b with ⟨_,_⟩|⟨_,_⟩|⟨_,_,q⟩ <;> try omega
  exact le_antisymm (le_of_not_gt fun l=>separa l q p) (le_of_not_gt fun l=>separa l p q)

theorem transporta (t : x ≡ u [MOD 729]) (d : x ≡ u [MOD 2^j])
    (l : k≤j) (q : cita u k) : cita x k := by
  have a : tipo x=tipo u := by unfold tipo;rw [show x%729=u%729 from t]
  rw [cita,a]
  rcases q with q|q|⟨p,h,g⟩
  · exact .inl q
  · exact .inr (.inl q)
  refine .inr (.inr ⟨p,h,?_⟩)
  rw [←g]
  exact (d.add_right 1).of_dvd (pow_dvd_pow 2 (by omega))

theorem llega (v : x ≡ u [MOD 2^j]) (w : y ≡ s [MOD 2^16])
    (q : k≤j) (l : j≤10) (h : iterar k u = iterar (16-j+k) s)
    (e : iterar j x = iterar 16 y) : iterar k x = iterar (16-j+k) y := by
  apply misma_rama (j:=j-k)
  · have f := recorte w (show 16-j+k≤16 by omega)
    rw [show 16-(16-j+k)=j-k by omega,←h] at f
    exact (recorte v q).trans f.symm
  rwa [←sumar,←sumar,Nat.add_sub_of_le q,show 16-j+k+(j-k)=16 by omega]

theorem impares (v : x ≡ u [MOD 2^j]) (w : y ≡ s [MOD 2^16])
    (q : k≤j) (l : j≤10) (b : 0<k)
    (e : iterar (k-1) u%2≠iterar (16-j+(k-1)) s%2) :
    iterar (k-1) x%2≠iterar (16-j+(k-1)) y%2 := by
  have a : iterar (k-1) x ≡ iterar (k-1) u [MOD 2] :=
    (recorte v (by omega)).of_dvd (pow_dvd_pow 2 (show 1≤j-(k-1) by omega))
  have c : iterar (16-j+(k-1)) y ≡ iterar (16-j+(k-1)) s [MOD 2] :=
    (recorte w (by omega)).of_dvd (pow_dvd_pow 2 (show 1≤16-(16-j+(k-1)) by omega))
  unfold Nat.ModEq at a c
  rwa [a,c]

theorem primera (p : viajero x) (q : viajero y) (l : j≤10)
    (e : iterar j x = iterar 16 y) :
    ∃ k≤j, cita x k ∧ iterar k x = iterar (16-j+k) y ∧
      ∀ i<k, iterar i x≠iterar (16-j+i) y := by
  obtain ⟨a,b⟩ := ley l p q rfl rfl e
  obtain ⟨m,z,c,t,_,_⟩ := extrae (certificado q) l a rfl rfl
  have c0 := b
  rw [mul_assoc] at c0
  have v := dos c0
  have w : y ≡ y%589824 [MOD 2^16] := by
    unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ (by decide : 2^16∣589824)]
  have f := limite p q (orden l p q e) l e
  have h := (CodexBResiduoTrazo.expresa
    (Nat.mod_lt x (by unfold CodexBResiduoTrazo.modulo;positivity) :
      x%CodexBResiduoTrazo.modulo j 2<CodexBResiduoTrazo.modulo j 2) rfl).1
  rw [h,(CodexBResiduoTrazo.expresa (J:=16) (K:=2) (r:=y%589824)
    (Nat.mod_lt y (by decide)) (x:=y) rfl).1] at f
  refine ⟨_,m,transporta (tres b (by omega)) v m z,llega v w m l c e,?_⟩
  intro i a0 g
  rcases t with t|t
  · omega
  have d := impares v w m l (by omega) t
  apply d
  have j0 : ∀ k, i<k → iterar (k-1) x = iterar (16-j+(k-1)) y := by
    intro k e0
    have u := continua g (k-1-i)
    rwa [add_assoc (16-j),Nat.add_sub_of_le (show i≤k-1 by omega)] at u
  rw [j0 _ a0]

end CodexBPuntoDeLaCita
#print axioms CodexBPuntoDeLaCita.unica
#print axioms CodexBPuntoDeLaCita.primera
