import CodexBCosteDirige

/- Codex B · Cota de crecimiento del primer candidato en todas las
   escalas. Para candidatos grandes la V de prueba cae en [2N,4N). -/
namespace CodexBUmbralPrecio
open Salidas Reinicios CodexBCabezaRecord CodexBPrimeroPrecio CodexBParejaPrecio
open CodexBTestigoPrecio CodexBCosteDirige CodexBRecordFinito CodexBRecordPrecio
open CodexBParejaFranja CodexBVertice CodexBFranja CodexBUvesDisjuntas
variable {x N M j k q : ℕ}

def C := 4*piso 2

theorem comun (h : Dirige x j) :
    2^j*iterar j x≤3^peso j x*x*C := by
  have a := controla h (by decide : 0<2)
  rw [show 2-1=1 by decide,one_mul] at a
  have g : 0<piso 2 := by unfold piso;positivity
  have p := (CodexBPrefijosPrecio.datos h).1
  have s : max x (2*piso 2)≤x*(2*piso 2) :=
    max_le (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_left _ p)
  exact a.trans ((Nat.mul_le_mul_left _ s).trans (by unfold C;ring_nf;exact le_rfl))

theorem candidato (h : Dirige x j) (v : x≤N) (l : C*N< iterar j x) : Acepta N x := by
  have p := (CodexBPrefijosPrecio.datos h).1
  have f : 2^j*N<3^peso j x*x := by
    apply Nat.lt_of_mul_lt_mul_right (a:=C)
    rw [mul_assoc,mul_comm N]
    exact (Nat.mul_lt_mul_of_pos_left l (by positivity)).trans_le (comun h)
  have w : ∃ i, 2^i*N<3^peso i x*x := ⟨j,f⟩
  have u : Cruce x N (Nat.find w) :=
    ⟨Nat.find_spec w,fun _ m=>le_of_not_gt (Nat.find_min w m)⟩
  exact ⟨p,v,_,u,CodexBCabezaRecord.antes (estricto u v) (Nat.find_min' w f) h⟩

theorem primero (l : 3≤N) (g : C*N+1<3^k) : V N<2^k := by
  by_cases a : N<2^k
  · exact (aceptado l).2.1.trans_lt a
  have p : 0<k := by by_contra! f;rw [show k=0 by omega,pow_zero] at g;omega
  obtain ⟨x,i,d,e,u⟩ := ganador p
  exact (CodexBPrimeroPrecio.cota (candidato d (by omega : x≤N) (by omega))).trans_lt u

theorem escala (l : 3≤N) : V N<2^(Nat.log 3 (C*N+1)+1) :=
  primero l (Nat.lt_pow_succ_log_self (by decide) _)

theorem cercano (f : Acepta N x) (g : piso q≤x) (l : 0<q) :
    2*(q-1)*sitio N x ≤ 3*q*N := by
  obtain ⟨t,h⟩ := cruce f
  have a := CodexBCosteDirige.alto h g l
  have u := salto t f.2.1
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^fecha N x)
  unfold sitio
  linarith only [Nat.mul_le_mul_left 2 a,Nat.mul_le_mul_left q u]

theorem franja (f : Acepta N x) (h : piso 5≤x) :
    Uve N (sitio N x) ∧ Fisico (sitio N x) (socio N x) ∧ Precio (sitio N x) x := by
  obtain ⟨p,g⟩ := lectura f
  have t := cercano f h (by decide)
  have v := CodexBParejaPrecio.alto f
  exact ⟨⟨v.le,by omega,p⟩,g⟩

end CodexBUmbralPrecio

#print axioms CodexBUmbralPrecio.comun
#print axioms CodexBUmbralPrecio.escala
#print axioms CodexBUmbralPrecio.cercano
#print axioms CodexBUmbralPrecio.franja

