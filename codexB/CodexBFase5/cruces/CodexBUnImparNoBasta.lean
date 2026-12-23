import CodexBTodosLosPadresEnCadaGrupo

/- Codex B · El primer bloque obliga a tomar de inmediato el
   predecesor impar. El segundo lo obliga otra vez antes de poder
   entrar en la progresión de salida del padre 8935. -/
namespace CodexBUnImparNoBasta
open Salidas (iterar T sumar)
open Reinicios (peso)
open CodexBClasesCriticas (pertenece clases)
open CodexBNudoDeV (En)
open CodexBEncuentroDieciseis (viajero en)
open CodexBVentanaPorCortes (visto)
open CodexBRedPorPrimerCorte (sigue)
open CodexBPresupuestoDeRodeo (Via)
open CodexBArco (eleva correcto)
open CodexBResiduoTrazo (expresa)
open CodexBVentanaTernaria (largo)
open CodexBCicloTernario (posicion)
set_option maxRecDepth 60000
set_option maxHeartbeats 40000000

def z := 128067937055
def u := 85378624703
def d := 7874257
def a := 9104046

theorem padre : CodexBArranque.Padre 8935 := by unfold CodexBArranque.Padre;decide +kernel
theorem prueba : peso 16 8935=13 ∧ iterar 16 8935=217403 := by decide +kernel

theorem uno : pertenece (2*z) :=
  ⟨(67849516456,23),by decide +kernel,by decide +kernel⟩

theorem reduce (h v j : ℕ) : 2^j*v%h=eleva h 8 2 j*v%h := by
  rw [correcto,Nat.mod_mul_mod]

theorem dos : pertenece (2^d*u) := by
  refine ⟨(26259057853,23),by decide +kernel,?_⟩
  rw [reduce]
  decide +kernel

theorem clave : 2^a*u ≡ 217403 [MOD 3^15] := by
  rw [Nat.ModEq,reduce]
  decide +kernel

attribute [local irreducible] T iterar peso clases QuinceMenos.pendientes z u d a
variable {x y v w k j n i : ℕ}

theorem bloquea (p : pertenece x) (l : 2∣x) : ¬visto 44 x := by
  apply CodexBRetrocesoDeUnaClase.libre_iff.mp
  apply (CodexBCortesCriticos.criterio.mpr ⟨p,?_⟩).2
  intro t
  have h := CodexBNudoDeV.cuatro (en t)
  omega

theorem pares (p : peso j x=0) : x=2^j*iterar j x := by
  induction j generalizing x with
  | zero => rw [iterar,pow_zero,one_mul]
  | succ j ih =>
    rw [peso] at p
    have e : x=2*T x := by rw [T,ite_eq_left (by omega)];omega
    rw [pow_succ',mul_assoc,iterar,←ih (by omega : peso j (T x)=0)]
    exact e

theorem dos_bloqueos {z u d : ℕ} (uno : pertenece (2*z))
    (dos : pertenece (2^d*u)) (hd : d≠0) (p : 3*u+1=2*z)
    (h : sigue (visto 44) x (i+1)) (e : iterar (i+1) x=z)
    (g : peso (i+1) x≤1) : ∃ j<d, x=2^j*u := by
  have b := h i (by omega)
  have c := bloquea uno (dvd_mul_right _ _)
  rw [sumar,iterar,iterar,T] at e
  rw [Cota.sumaPeso,show peso 1 (iterar i x)=iterar i x%2 by rw [peso,peso,add_zero]] at g
  split at e
  · exact (c (by rwa [←show iterar i x=2*z by omega])).elim
  have l : iterar i x=u := by omega
  have zero : peso i x=0 := by omega
  refine ⟨i,?_,by rw [pares zero,l]⟩
  by_contra! t
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le t
  rw [add_comm d r,Cota.sumaPeso] at zero
  rw [add_comm d r,sumar] at l
  have v := pares (by omega : peso d (iterar r x)=0)
  rw [l] at v
  have q := h r (by omega)
  rw [v] at q
  exact bloquea dos (dvd_mul_of_dvd_left (dvd_pow_self 2 hd) _) q

theorem forzado (h : sigue (visto 44) x (i+1)) (e : iterar (i+1) x=z)
    (g : peso (i+1) x≤1) : ∃ j<d, x=2^j*u :=
  dos_bloqueos uno dos (by unfold d;decide) (by unfold u z;decide) h e g

theorem falta (p : x ≡ 217403 [MOD 3^15]) (n : ℕ) : ¬Via x z n 1 := by
  rintro ⟨j,_,h,e,q⟩
  cases j with
  | zero =>
    rw [iterar] at e
    subst x
    unfold z at p
    exact (by decide : ¬128067937055 ≡ 217403 [MOD 3^15]) p
  | succ j =>
    obtain ⟨i,m,rfl⟩ := forzado h e q
    have r : Nat.Coprime (3^15) u := by unfold u;decide
    have b := Nat.ModEq.cancel_right_of_coprime r (clave.trans p.symm)
    have t := posicion (k:=14) b (by unfold a largo;decide)
    have v : d≤a := by unfold d a;decide
    exact m.not_ge (v.trans (t.le.trans (Nat.mod_le _ _)))

theorem imposible (p : En 8935 y) (n : ℕ) : ¬Via (iterar 16 y) z n 1 := by
  have g := (expresa (J:=16) (K:=2) (x:=y) (r:=8935) (by decide) p.2).2
  rw [prueba.1,prueba.2] at g
  exact falta g n

theorem exacto :
    (∀ r, CodexBArranque.Padre r → ∀ v, v%3≠0 → ∃ y, En r y ∧ Via (iterar 16 y) v 516560918 2) ∧
    (∀ n, ¬∃ y, En 8935 y ∧ Via (iterar 16 y) z n 1) :=
  ⟨fun _ p _ q=>CodexBTodosLosPadresEnCadaGrupo.dos_impares p q,
    fun n ⟨_,g,b⟩=>imposible g n b⟩

end CodexBUnImparNoBasta
#print axioms CodexBUnImparNoBasta.dos
#print axioms CodexBUnImparNoBasta.clave
#print axioms CodexBUnImparNoBasta.forzado
#print axioms CodexBUnImparNoBasta.imposible
#print axioms CodexBUnImparNoBasta.exacto
