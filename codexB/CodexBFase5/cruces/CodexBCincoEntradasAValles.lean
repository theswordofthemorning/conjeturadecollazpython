import CodexBDestinosDeLosPuentes

/- Codex B · R210. Fijados el destino y cualquier precisión
   ternaria en el origen, hay entradas por cada una de las
   cinco terminaciones binarias de un valle. -/
namespace CodexBCincoEntradasAValles
open CodexBAntesDeDosImpares (sigue)
open CodexBVallesYAltos (Valle Alto Sube minimo)
open CodexBCancelaLaSubida (normal subiendo fija)
open CodexBInicioDeUnaSubida (Entra crece)
open CodexBCuatroFormulasParaTodos (regla donde)
open CodexBDosSustituciones (Regla)
open CodexBDocePuentes (Puente sitio)
open CodexBDestinosDeLosPuentes (usa eleva)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b r s t u v k m n H B : ℕ}
set_option maxHeartbeats 1850000

def Entrada (u a H B : ℕ) :=
  ∃ r, B<r ∧ r≡a [MOD 8] ∧ r≡a [MOD 3^(H+2)] ∧ Puente r (sitio u)

theorem mismo (q : 0<r) (e : Regla r s) : normal s=normal r := by
  have l := crece q e
  rw [←regla e]
  exact (subiendo q ((donde q).mp (by rw [regla e];exact l))).symm

theorem levanta (k t : ℕ) (q : 0<t) : normal (3^k*t)=normal (2^k*t) := by
  induction k generalizing t with
  | zero => rw [pow_zero,pow_zero]
  | succ k ih =>
    rw [pow_succ,mul_assoc,ih (3*t) (by positivity),mul_left_comm (2^k) 3,
        pow_succ',mul_assoc]
    exact mismo (by positivity) (.inl ⟨_,rfl,rfl⟩)

theorem binaria (l : 3≤n) (u : ℕ) : (2^n*u+1)%8=1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,mul_assoc]
  omega

theorem origen (h : Valle a) (q : r≡a [MOD 8]) (e : r≡a [MOD 3^(H+2)]) :
    normal r=r := by
  have m : r≡a [MOD 9] := e.of_dvd (by rw [pow_add];exact dvd_mul_left _ _)
  unfold Nat.ModEq at q m
  apply fija
  unfold Valle Entra Sube at *
  omega

theorem dos (h : Valle a) (p : u%3≠0) (l : a%8=2) (H B : ℕ) : Entrada u a H B := by
  obtain ⟨t,n,g,c,e,w⟩ := eleva p (by decide : 0<4) (a/2) (H+2) B
  have j := binaria c u
  have b : 2*t≡a [MOD 8] := by unfold Nat.ModEq;omega
  have f : 2*t≡a [MOD 3^(H+2)] := (e.mul_left 2).trans (by rw [show 2*(a/2)=a by omega])
  refine ⟨_,by omega,b,f,usa (k:=3*t) (by omega) (.inl (by omega)) c (.inr (by omega)) ?_⟩
  exact (levanta 1 t (by omega)).trans (origen h b f)

theorem seis (h : Valle a) (p : u%3≠0) (l : a%8=6) (H B : ℕ) : Entrada u a H B := by
  obtain ⟨t,n,g,c,e,w⟩ := eleva p (by decide : 0<3) (a/2) (H+2) B
  have j := binaria c u
  have b : 2*t≡a [MOD 8] := by unfold Nat.ModEq;omega
  have f : 2*t≡a [MOD 3^(H+2)] := (e.mul_left 2).trans (by rw [show 2*(a/2)=a by omega])
  refine ⟨_,by omega,b,f,usa (k:=3*t) (by omega) (.inl (by omega)) c (.inl (by omega)) ?_⟩
  exact (levanta 1 t (by omega)).trans (origen h b f)

theorem cuatro (h : Valle a) (p : u%3≠0) (l : a%8=4) (H B : ℕ) : Entrada u a H B := by
  obtain ⟨t,n,g,c,e,w⟩ := eleva p (by decide : 0<4) (a/4) (H+2) B
  have j := binaria c u
  have b : 4*t≡a [MOD 8] := by unfold Nat.ModEq;omega
  have f : 4*t≡a [MOD 3^(H+2)] := (e.mul_left 4).trans (by rw [show 4*(a/4)=a by omega])
  refine ⟨_,by omega,b,f,usa (k:=9*t) (by omega) (.inl (by omega)) c (.inl (by omega)) ?_⟩
  exact (levanta 2 t (by omega)).trans (origen h b f)

theorem cero (h : Valle a) (p : u%3≠0) (l : a%8=0) (H B : ℕ) : Entrada u a H B := by
  obtain ⟨t,n,g,c,e,w⟩ := eleva p (by decide : 0<5) (a/8) (H+2) B
  have j := binaria c u
  have b : 8*t≡a [MOD 8] := by unfold Nat.ModEq;omega
  have f : 8*t≡a [MOD 3^(H+2)] := (e.mul_left 8).trans (by rw [show 8*(a/8)=a by omega])
  refine ⟨_,by omega,b,f,usa (k:=27*t) (by omega) (.inl (by omega)) c (.inl (by omega)) ?_⟩
  exact (levanta 3 t (by omega)).trans (origen h b f)

theorem siete (h : Valle a) (p : u%3≠0) (l : a%8=7) (H B : ℕ) : Entrada u a H B := by
  obtain ⟨k,n,g,c,e,w⟩ := eleva p (by decide : 0<2) (9*(a/8)+8) (2+(H+2)) (9*B+8)
  rw [pow_add] at e
  have j : k%9=8 := by
    have v : k≡9*(a/8)+8 [MOD 9] := e.of_dvd (dvd_mul_right _ _)
    unfold Nat.ModEq at v
    omega
  obtain ⟨t,rfl⟩ := (show ∃ t, k=9*t+8 from ⟨k/9,by omega⟩)
  have q : t≡a/8 [MOD 3^(H+2)] := by
    have y : 9*t≡9*(a/8) [MOD 9*3^(H+2)] := Nat.ModEq.add_right_cancel' 8 e
    unfold Nat.ModEq at *
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at y
    omega
  have b : 8*t+7≡a [MOD 8] := by unfold Nat.ModEq;omega
  have f : 8*t+7≡a [MOD 3^(H+2)] := ((q.mul_left 8).add_right 7).trans
    (by rw [show 8*(a/8)+7=a by omega])
  refine ⟨_,by omega,b,f,usa (k:=9*t+8) (by omega) (.inr j) c (.inl w) ?_⟩
  exact (mismo (by omega : 0<8*t+7) (.inr ⟨t,rfl,rfl⟩)).trans (origen h b f)

end CodexBCincoEntradasAValles
#print axioms CodexBCincoEntradasAValles.levanta
#print axioms CodexBCincoEntradasAValles.dos
#print axioms CodexBCincoEntradasAValles.seis
#print axioms CodexBCincoEntradasAValles.cuatro
#print axioms CodexBCincoEntradasAValles.cero
#print axioms CodexBCincoEntradasAValles.siete
