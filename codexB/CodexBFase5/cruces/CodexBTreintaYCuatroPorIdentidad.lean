import CodexBSaldoDeLaOtraEntrada

/- Codex B · R245. Se compara el mínimo de toda la clase
   de sitios con el de un solo recorrido. Sólo se añade al
   lector la otra entrada obligatoria en DDE. -/
namespace CodexBTreintaYCuatroPorIdentidad
open CodexBCincoLetras (Letra)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBLectorDeTresPosiciones (Registro paga abierta clave alguna sigue alguna_de acepta queda)
open CodexBSaldoDeLosPrefijos (Desde saldo letra marca paso cero mayor)
open CodexBTestigoDeUnaSubida (Pasado Evita Hallazgo lee_marca)
open CodexBLaOtraEntradaDDE (Primero de_clase)
open CodexBSaldoDeLaOtraEntrada (alto exige)
open CodexBVueltaRealEnCadaNivel (sube)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x i n N : ℕ} {L : Registro}
set_option maxHeartbeats 1650000
set_option maxRecDepth 25000

def busca : ℕ → Letra → Letra → ℕ → Registro → Bool
  | 0,_,_,_,_ => true
  | n+1,a,u,s,L =>
    match paga s a u with
    | none => false
    | some t => alguna fun v =>
      abierta v (paga t u v) && alto s a u v && sigue (clave 2 a u v) s L &&
        busca n u v t ((clave 2 a u v,s)::L)

def prueba (n : ℕ) := alguna fun a=>alguna fun u=>busca n a u 0 []

set_option maxHeartbeats 180000000 in
theorem tabla : prueba 35=false ∧ prueba 34=true := by decide +kernel

theorem lector (p : Primero x) (e : ¬Identicos x 1) (a : Evita x 2 N)
    (u : i+n≤N+1) (h : Pasado x 2 i L) :
    busca n (letra x i) (letra x (i+1)) (saldo x i) L=true := by
  have g := de_clase p e
  induction n generalizing i L with
  | zero => rfl
  | succ n ih =>
    rw [busca,paso g i]
    apply alguna_de (letra x (i+2))
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨⟨?_,exige p e i⟩,acepta ?_⟩,ih (i:= i+1) (by omega) ?_⟩
    · rw [paso g (i+1)]
      exact queda (paso g (i+2))
    · intro v l k
      obtain ⟨j,t,rfl⟩ := h v l
      exact a j i t (by omega) k.symm
    · intro v l
      rcases List.mem_cons.mp l with r|r
      · exact ⟨i,by omega,r⟩
      obtain ⟨j,k,q⟩ := h v r
      exact ⟨j,by omega,q⟩

theorem obliga (p : Primero x) (e : ¬Identicos x 1) : ¬Evita x 2 34 := by
  intro a
  have t : prueba 35=true := by
    apply alguna_de (letra x 0)
    apply alguna_de (letra x 1)
    have h := lector (n:=35) (i:=0) (L:=[]) p e a (by decide) (by simp [Pasado])
    rw [cero] at h
    exact h
  exact Bool.noConfusion (tabla.1.symm.trans t)

theorem treinta_y_cuatro (p : Primero x) (e : ¬Identicos x 1) : Hallazgo x 2 34 := by
  have r := obliga p e
  unfold Evita at r
  push Not at r
  obtain ⟨i,j,z,t,h,u⟩ := r
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le z.le
  have v := mayor (de_clase p e) (by omega : 0<d) (by omega) u
  have a := lee_marca (by decide) h
  rw [add_comm i d,Function.iterate_add_apply] at a
  exact ⟨i,d,t,⟨by omega,a,sube (mantiene p.1 i) v⟩,v⟩

theorem descarta (p : Primero x) (g : ¬Hallazgo x 2 34) : Identicos x 1 :=
  Classical.byContradiction fun h=>g (treinta_y_cuatro p h)

end CodexBTreintaYCuatroPorIdentidad
#print axioms CodexBTreintaYCuatroPorIdentidad.tabla
#print axioms CodexBTreintaYCuatroPorIdentidad.lector
#print axioms CodexBTreintaYCuatroPorIdentidad.obliga
#print axioms CodexBTreintaYCuatroPorIdentidad.treinta_y_cuatro
#print axioms CodexBTreintaYCuatroPorIdentidad.descarta

