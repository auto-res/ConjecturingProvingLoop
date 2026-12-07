import subprocess
import sys
import threading
import time
import unittest

from lean_client import LeanClient


class LeanClientTests(unittest.TestCase):
    def make_client(self, script):
        client = LeanClient.__new__(LeanClient)
        client.proc = subprocess.Popen(
            [sys.executable, "-u", "-c", script],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf-8",
            text=True,
        )

        def cleanup():
            if client.proc.poll() is None:
                client.proc.kill()
            client.proc.wait()
            client.proc.stdin.close()
            client.proc.stdout.close()

        self.addCleanup(cleanup)
        return client

    def test_stalled_response_times_out_without_waiting_for_reader(self):
        client = self.make_client("import time; time.sleep(30)")
        watchdog = threading.Timer(3, client.proc.kill)
        watchdog.start()
        self.addCleanup(watchdog.cancel)
        started = time.monotonic()
        with self.assertRaisesRegex(Exception, "Timeout waiting for response"):
            client.send_reql("example : True := by trivial", "", timeout=0.1)
        self.assertLess(time.monotonic() - started, 2)
        self.assertIsNotNone(client.proc.poll())

    def test_multiline_json_response_is_preserved(self):
        client = self.make_client(
            "import sys, time; sys.stdin.readline(); "
            "print('{', flush=True); time.sleep(0.05); "
            "print('\"env\": 1}', flush=True); time.sleep(30)"
        )
        self.assertEqual(client.send_reql("example : True := by trivial", "", timeout=2),
                         {"env": 1})


if __name__ == "__main__":
    unittest.main()
